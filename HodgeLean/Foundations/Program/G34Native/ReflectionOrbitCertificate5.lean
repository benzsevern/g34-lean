module

public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate4

@[expose] public section

/-! # Integer reflection certificate 6 -/
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
namespace HodgeLean.Foundations.Program.G34Native

/-- Indices of the images under printed reflection 6.
Source: G34 v1.5, Appendix A, reflection formula; verified by the integer identity below. -/
def reflectionOrbitTransitionBlocks5 : Array (Array Nat) := #[
  #[0, 11, 2, 3, 20, 5, 6, 39, 8, 42, 10, 1, 55, 13, 70, 15, 16, 86, 91, 85, 4, 21, 22, 114, 24, 100, 101],
  #[47, 136, 29, 30, 141, 32, 150, 34, 35, 128, 167, 174, 7, 175, 41, 9, 43, 94, 195, 197, 27, 184, 49, 50, 72, 52, 53],
  #[231, 12, 239, 234, 235, 250, 127, 61, 62, 263, 64, 266, 268, 67, 271, 277, 14, 280, 51, 73, 290, 75, 76, 292, 78, 303, 305],
  #[90, 82, 83, 276, 19, 17, 207, 324, 326, 81, 18, 330, 334, 44, 278, 320, 194, 98, 349, 25, 26, 203, 103, 366, 105, 369, 372],
  #[162, 109, 377, 382, 385, 342, 23, 388, 116, 117, 118, 119, 120, 243, 354, 404, 353, 269, 202, 60, 36, 358, 181, 131, 415, 133, 416],
  #[135, 28, 137, 138, 405, 430, 31, 142, 143, 432, 418, 146, 147, 450, 456, 33, 457, 152, 463, 154, 464, 156, 227, 465, 178, 160, 468],
  #[108, 163, 384, 165, 166, 37, 476, 477, 482, 171, 172, 173, 38, 40, 176, 486, 159, 352, 180, 130, 412, 496, 48, 501, 186, 187, 244],
  #[189, 336, 514, 192, 391, 97, 45, 487, 46, 520, 199, 200, 201, 126, 102, 363, 205, 483, 87, 498, 209, 537, 539, 265, 213, 261, 543],
  #[216, 217, 497, 219, 220, 284, 222, 223, 553, 532, 226, 157, 228, 267, 499, 54, 232, 558, 57, 58, 236, 562, 534, 56, 240, 409, 242],
  #[121, 188, 401, 396, 247, 322, 272, 59, 545, 411, 253, 357, 580, 573, 257, 258, 259, 260, 214, 540, 63, 264, 212, 65, 229, 66, 125],
  #[270, 68, 249, 591, 274, 556, 84, 69, 95, 279, 71, 596, 282, 555, 221, 285, 566, 287, 599, 289, 74, 437, 77, 293, 598, 295, 608],
  #[297, 298, 617, 300, 301, 302, 79, 304, 80, 306, 327, 329, 328, 408, 311, 392, 313, 627, 315, 622, 492, 629, 595, 96, 355, 248, 323],
  #[88, 417, 89, 307, 309, 308, 92, 331, 635, 491, 93, 335, 190, 337, 577, 571, 541, 341, 113, 343, 344, 524, 643, 644, 592, 99, 645],
  #[351, 179, 124, 122, 321, 426, 254, 129, 359, 360, 361, 362, 204, 402, 650, 104, 387, 368, 106, 561, 371, 107, 373, 495, 656, 506, 110],
  #[536, 379, 380, 381, 111, 659, 164, 112, 500, 367, 115, 389, 390, 193, 312, 393, 394, 564, 246, 397, 567, 522, 535, 245, 364, 672, 123],
  #[139, 406, 407, 310, 241, 570, 252, 182, 413, 414, 132, 134, 325, 145, 419, 420, 421, 682, 687, 424, 605, 356, 427, 428, 690, 140, 670],
  #[144, 433, 434, 435, 436, 291, 691, 460, 440, 621, 698, 443, 699, 445, 510, 509, 448, 449, 148, 642, 704, 516, 454, 455, 149, 151, 707],
  #[459, 439, 695, 462, 153, 155, 158, 494, 467, 161, 469, 470, 531, 472, 473, 474, 475, 168, 169, 633, 479, 529, 481, 170, 206, 484, 661],
  #[177, 196, 632, 548, 490, 333, 317, 493, 466, 374, 183, 218, 208, 230, 386, 185, 651, 503, 641, 505, 376, 507, 508, 447, 446, 688, 512],
  #[640, 191, 706, 453, 517, 518, 519, 198, 521, 399, 523, 345, 525, 594, 584, 528, 480, 530, 471, 225, 533, 238, 400, 378, 210, 538, 211],
  #[262, 340, 542, 215, 544, 251, 673, 547, 489, 549, 568, 720, 552, 224, 554, 283, 275, 557, 233, 559, 560, 370, 237, 619, 395, 565, 286],
  #[398, 550, 569, 410, 339, 572, 256, 630, 631, 576, 338, 724, 689, 255, 581, 582, 583, 527, 585, 586, 587, 588, 589, 734, 273, 348, 593],
  #[526, 319, 281, 719, 294, 288, 600, 601, 602, 603, 653, 425, 606, 694, 296, 609, 677, 611, 676, 613, 614, 615, 681, 299, 618, 563, 620],
  #[441, 316, 705, 664, 646, 626, 314, 716, 318, 574, 575, 488, 478, 634, 332, 685, 637, 638, 730, 513, 504, 451, 346, 347, 350, 625, 647],
  #[648, 649, 365, 502, 652, 604, 654, 741, 375, 657, 665, 383, 660, 485, 711, 674, 624, 658, 666, 732, 668, 669, 431, 671, 403, 546, 663],
  #[675, 612, 610, 678, 679, 749, 616, 422, 683, 684, 636, 738, 423, 511, 579, 429, 438, 710, 728, 607, 461, 696, 697, 442, 444, 709, 701],
  #[702, 703, 452, 623, 515, 458, 708, 700, 692, 662, 712, 748, 714, 715, 628, 717, 718, 597, 551, 721, 722, 723, 578, 755, 726, 746, 693],
  #[729, 639, 731, 667, 733, 590, 735, 739, 737, 686, 736, 740, 655, 742, 743, 744, 745, 727, 747, 713, 680, 750, 751, 752, 753, 754, 725]
 ]

/-- Bounded lookup of the image index.
Source: the explicit integer reflection certificate below. -/
def reflectionOrbitTransition5 (j : Nat) : Nat :=
  (reflectionOrbitTransitionBlocks5[j / 27]!)[j % 27]!

/-- Integer identities for orbit entries 0 through 20.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_0 :
    (List.range' 0 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 21 through 41.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_1 :
    (List.range' 21 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 42 through 62.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_2 :
    (List.range' 42 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 63 through 83.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_3 :
    (List.range' 63 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 84 through 104.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_4 :
    (List.range' 84 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 105 through 125.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_5 :
    (List.range' 105 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 126 through 146.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_6 :
    (List.range' 126 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 147 through 167.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_7 :
    (List.range' 147 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 168 through 188.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_8 :
    (List.range' 168 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 189 through 209.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_9 :
    (List.range' 189 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 210 through 230.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_10 :
    (List.range' 210 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 231 through 251.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_11 :
    (List.range' 231 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 252 through 272.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_12 :
    (List.range' 252 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 273 through 293.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_13 :
    (List.range' 273 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 294 through 314.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_14 :
    (List.range' 294 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 315 through 335.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_15 :
    (List.range' 315 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 336 through 356.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_16 :
    (List.range' 336 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 357 through 377.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_17 :
    (List.range' 357 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 378 through 398.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_18 :
    (List.range' 378 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 399 through 419.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_19 :
    (List.range' 399 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 420 through 440.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_20 :
    (List.range' 420 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 441 through 461.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_21 :
    (List.range' 441 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 462 through 482.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_22 :
    (List.range' 462 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 483 through 503.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_23 :
    (List.range' 483 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 504 through 524.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_24 :
    (List.range' 504 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 525 through 545.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_25 :
    (List.range' 525 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 546 through 566.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_26 :
    (List.range' 546 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 567 through 587.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_27 :
    (List.range' 567 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 588 through 608.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_28 :
    (List.range' 588 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 609 through 629.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_29 :
    (List.range' 609 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 630 through 650.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_30 :
    (List.range' 630 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 651 through 671.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_31 :
    (List.range' 651 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 672 through 692.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_32 :
    (List.range' 672 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 693 through 713.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_33 :
    (List.range' 693 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 714 through 734.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_34 :
    (List.range' 714 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 735 through 755.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate5_35 :
    (List.range' 735 21).all (fun j ↦
      decide ((reflectionOrbitTransition5 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- The bounded image and integer reflection equation for each stored vector.
Source: G34 v1.5, Appendix A; the preceding finite integer certificates. -/
theorem reflectionOrbitCertificate5 (j : Fin 756) :
    (reflectionOrbitTransition5 j.val) < 756 ∧
    ∀ k : Fin 6, 3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 j.val))) k =
      reflectionIntegerNumerator 5 ((reflectionOrbitEntry j.val)) k := by
  have hbound : j.val / 21 < 36 := by omega
  have hc : (List.range' (j.val / 21 * 21) 21).all (fun n ↦
      decide ((reflectionOrbitTransition5 n) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition5 n))) k =
          reflectionIntegerNumerator 5 ((reflectionOrbitEntry n)) k)) = true := by
    interval_cases h : j.val / 21
    · exact reflectionOrbitCertificate5_0
    · exact reflectionOrbitCertificate5_1
    · exact reflectionOrbitCertificate5_2
    · exact reflectionOrbitCertificate5_3
    · exact reflectionOrbitCertificate5_4
    · exact reflectionOrbitCertificate5_5
    · exact reflectionOrbitCertificate5_6
    · exact reflectionOrbitCertificate5_7
    · exact reflectionOrbitCertificate5_8
    · exact reflectionOrbitCertificate5_9
    · exact reflectionOrbitCertificate5_10
    · exact reflectionOrbitCertificate5_11
    · exact reflectionOrbitCertificate5_12
    · exact reflectionOrbitCertificate5_13
    · exact reflectionOrbitCertificate5_14
    · exact reflectionOrbitCertificate5_15
    · exact reflectionOrbitCertificate5_16
    · exact reflectionOrbitCertificate5_17
    · exact reflectionOrbitCertificate5_18
    · exact reflectionOrbitCertificate5_19
    · exact reflectionOrbitCertificate5_20
    · exact reflectionOrbitCertificate5_21
    · exact reflectionOrbitCertificate5_22
    · exact reflectionOrbitCertificate5_23
    · exact reflectionOrbitCertificate5_24
    · exact reflectionOrbitCertificate5_25
    · exact reflectionOrbitCertificate5_26
    · exact reflectionOrbitCertificate5_27
    · exact reflectionOrbitCertificate5_28
    · exact reflectionOrbitCertificate5_29
    · exact reflectionOrbitCertificate5_30
    · exact reflectionOrbitCertificate5_31
    · exact reflectionOrbitCertificate5_32
    · exact reflectionOrbitCertificate5_33
    · exact reflectionOrbitCertificate5_34
    · exact reflectionOrbitCertificate5_35
  have hm : j.val ∈ List.range' (j.val / 21 * 21) 21 := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp hc j.val hm
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact h

#print axioms reflectionOrbitCertificate5
end HodgeLean.Foundations.Program.G34Native
