module

public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate5

@[expose] public section

/-! # Integer reflection certificate 7 -/
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
namespace HodgeLean.Foundations.Program.G34Native

/-- Indices of the images under printed reflection 7.
Source: G34 v1.5, Appendix A, reflection formula; verified by the integer identity below. -/
def reflectionOrbitTransitionBlocks6 : Array (Array Nat) := #[
  #[5, 12, 15, 21, 25, 0, 35, 40, 43, 48, 53, 55, 1, 61, 71, 2, 83, 79, 92, 96, 100, 3, 22, 115, 119, 4, 26],
  #[126, 56, 75, 67, 125, 147, 151, 156, 6, 58, 168, 69, 175, 7, 180, 184, 8, 190, 196, 198, 202, 9, 209, 219, 221, 222, 10],
  #[229, 11, 28, 57, 36, 227, 60, 13, 258, 256, 64, 65, 66, 30, 68, 38, 280, 14, 284, 160, 74, 29, 76, 77, 301, 17, 288],
  #[309, 313, 16, 317, 320, 303, 87, 325, 89, 328, 330, 18, 333, 336, 95, 19, 97, 341, 281, 20, 101, 356, 362, 339, 105, 106, 237],
  #[188, 279, 215, 111, 347, 387, 388, 23, 390, 393, 118, 24, 120, 398, 122, 396, 124, 31, 27, 127, 235, 286, 130, 131, 132, 236, 210],
  #[421, 239, 240, 428, 164, 340, 269, 142, 389, 144, 408, 445, 32, 451, 273, 457, 33, 459, 383, 154, 155, 34, 250, 158, 159, 73, 161],
  #[244, 163, 139, 247, 473, 476, 37, 169, 480, 257, 274, 484, 277, 39, 200, 204, 178, 179, 41, 181, 494, 183, 42, 185, 186, 187, 108],
  #[189, 44, 500, 518, 193, 194, 487, 45, 520, 46, 427, 176, 528, 47, 426, 177, 521, 241, 207, 208, 49, 134, 211, 535, 213, 214, 110],
  #[380, 525, 546, 50, 323, 51, 52, 223, 224, 338, 242, 59, 228, 54, 230, 267, 557, 233, 234, 128, 133, 107, 510, 136, 137, 206, 226],
  #[567, 162, 245, 404, 165, 548, 249, 157, 364, 431, 253, 283, 255, 63, 171, 62, 259, 559, 261, 262, 573, 264, 400, 266, 231, 268, 141],
  #[587, 271, 272, 149, 172, 275, 492, 174, 278, 109, 70, 99, 282, 254, 72, 572, 129, 287, 80, 602, 290, 314, 292, 419, 294, 609, 610],
  #[297, 331, 299, 549, 78, 542, 86, 304, 599, 614, 307, 308, 81, 418, 311, 624, 82, 291, 344, 316, 84, 318, 319, 85, 321, 489, 220],
  #[417, 88, 326, 327, 90, 329, 91, 298, 332, 93, 491, 335, 94, 547, 225, 104, 140, 98, 367, 343, 315, 639, 346, 112, 348, 596, 350],
  #[481, 352, 353, 354, 355, 102, 555, 566, 638, 360, 361, 103, 486, 251, 365, 571, 342, 448, 369, 370, 371, 562, 507, 374, 375, 376, 543],
  #[378, 544, 216, 434, 382, 153, 405, 644, 514, 113, 114, 143, 116, 391, 664, 117, 668, 395, 123, 406, 121, 399, 265, 401, 545, 403, 246],
  #[384, 397, 407, 145, 483, 410, 670, 466, 414, 413, 415, 537, 324, 310, 293, 601, 135, 681, 563, 424, 425, 203, 199, 138, 429, 541, 252],
  #[432, 593, 381, 435, 436, 627, 653, 439, 440, 441, 578, 443, 444, 146, 534, 447, 368, 519, 642, 148, 452, 705, 589, 505, 591, 150, 676],
  #[152, 460, 709, 588, 659, 464, 465, 412, 530, 468, 469, 552, 471, 586, 166, 715, 475, 167, 477, 478, 479, 170, 351, 529, 409, 173, 485],
  #[363, 195, 488, 322, 490, 334, 276, 493, 182, 495, 496, 673, 498, 499, 191, 501, 502, 722, 504, 455, 506, 373, 649, 509, 238, 727, 512],
  #[513, 386, 515, 623, 517, 192, 449, 197, 205, 522, 581, 730, 217, 526, 527, 201, 482, 467, 531, 577, 533, 446, 212, 536, 416, 582, 539],
  #[540, 430, 302, 377, 379, 402, 218, 337, 248, 300, 550, 551, 470, 553, 554, 357, 556, 232, 558, 260, 560, 561, 372, 423, 564, 565, 358],
  #[243, 568, 569, 570, 366, 285, 263, 574, 575, 717, 532, 442, 579, 580, 523, 538, 583, 584, 585, 472, 270, 462, 454, 590, 456, 592, 433],
  #[594, 595, 349, 597, 598, 305, 626, 420, 289, 603, 691, 605, 684, 607, 677, 295, 296, 696, 707, 613, 306, 615, 682, 617, 652, 687, 675],
  #[621, 622, 516, 312, 628, 600, 437, 625, 629, 630, 631, 632, 633, 634, 635, 636, 740, 359, 345, 640, 641, 450, 643, 385, 645, 716, 718],
  #[648, 508, 650, 651, 618, 438, 733, 655, 656, 657, 658, 463, 744, 661, 662, 663, 392, 665, 666, 667, 394, 669, 411, 701, 672, 497, 674],
  #[620, 458, 608, 678, 679, 680, 422, 616, 751, 606, 685, 686, 619, 746, 689, 690, 604, 692, 693, 694, 700, 611, 726, 724, 699, 695, 671],
  #[729, 703, 704, 453, 706, 612, 708, 461, 710, 711, 712, 713, 714, 474, 646, 576, 647, 719, 720, 723, 503, 721, 698, 725, 697, 511, 728],
  #[702, 524, 731, 732, 654, 734, 735, 736, 737, 738, 739, 637, 741, 742, 752, 660, 745, 688, 747, 748, 749, 750, 683, 743, 753, 754, 755]
 ]

/-- Bounded lookup of the image index.
Source: the explicit integer reflection certificate below. -/
def reflectionOrbitTransition6 (j : Nat) : Nat :=
  (reflectionOrbitTransitionBlocks6[j / 27]!)[j % 27]!

/-- Integer identities for orbit entries 0 through 20.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_0 :
    (List.range' 0 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 21 through 41.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_1 :
    (List.range' 21 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 42 through 62.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_2 :
    (List.range' 42 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 63 through 83.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_3 :
    (List.range' 63 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 84 through 104.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_4 :
    (List.range' 84 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 105 through 125.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_5 :
    (List.range' 105 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 126 through 146.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_6 :
    (List.range' 126 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 147 through 167.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_7 :
    (List.range' 147 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 168 through 188.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_8 :
    (List.range' 168 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 189 through 209.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_9 :
    (List.range' 189 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 210 through 230.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_10 :
    (List.range' 210 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 231 through 251.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_11 :
    (List.range' 231 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 252 through 272.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_12 :
    (List.range' 252 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 273 through 293.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_13 :
    (List.range' 273 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 294 through 314.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_14 :
    (List.range' 294 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 315 through 335.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_15 :
    (List.range' 315 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 336 through 356.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_16 :
    (List.range' 336 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 357 through 377.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_17 :
    (List.range' 357 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 378 through 398.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_18 :
    (List.range' 378 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 399 through 419.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_19 :
    (List.range' 399 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 420 through 440.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_20 :
    (List.range' 420 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 441 through 461.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_21 :
    (List.range' 441 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 462 through 482.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_22 :
    (List.range' 462 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 483 through 503.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_23 :
    (List.range' 483 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 504 through 524.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_24 :
    (List.range' 504 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 525 through 545.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_25 :
    (List.range' 525 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 546 through 566.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_26 :
    (List.range' 546 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 567 through 587.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_27 :
    (List.range' 567 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 588 through 608.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_28 :
    (List.range' 588 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 609 through 629.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_29 :
    (List.range' 609 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 630 through 650.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_30 :
    (List.range' 630 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 651 through 671.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_31 :
    (List.range' 651 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 672 through 692.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_32 :
    (List.range' 672 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 693 through 713.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_33 :
    (List.range' 693 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 714 through 734.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_34 :
    (List.range' 714 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 735 through 755.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate6_35 :
    (List.range' 735 21).all (fun j ↦
      decide ((reflectionOrbitTransition6 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- The bounded image and integer reflection equation for each stored vector.
Source: G34 v1.5, Appendix A; the preceding finite integer certificates. -/
theorem reflectionOrbitCertificate6 (j : Fin 756) :
    (reflectionOrbitTransition6 j.val) < 756 ∧
    ∀ k : Fin 6, 3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 j.val))) k =
      reflectionIntegerNumerator 6 ((reflectionOrbitEntry j.val)) k := by
  have hbound : j.val / 21 < 36 := by omega
  have hc : (List.range' (j.val / 21 * 21) 21).all (fun n ↦
      decide ((reflectionOrbitTransition6 n) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition6 n))) k =
          reflectionIntegerNumerator 6 ((reflectionOrbitEntry n)) k)) = true := by
    interval_cases h : j.val / 21
    · exact reflectionOrbitCertificate6_0
    · exact reflectionOrbitCertificate6_1
    · exact reflectionOrbitCertificate6_2
    · exact reflectionOrbitCertificate6_3
    · exact reflectionOrbitCertificate6_4
    · exact reflectionOrbitCertificate6_5
    · exact reflectionOrbitCertificate6_6
    · exact reflectionOrbitCertificate6_7
    · exact reflectionOrbitCertificate6_8
    · exact reflectionOrbitCertificate6_9
    · exact reflectionOrbitCertificate6_10
    · exact reflectionOrbitCertificate6_11
    · exact reflectionOrbitCertificate6_12
    · exact reflectionOrbitCertificate6_13
    · exact reflectionOrbitCertificate6_14
    · exact reflectionOrbitCertificate6_15
    · exact reflectionOrbitCertificate6_16
    · exact reflectionOrbitCertificate6_17
    · exact reflectionOrbitCertificate6_18
    · exact reflectionOrbitCertificate6_19
    · exact reflectionOrbitCertificate6_20
    · exact reflectionOrbitCertificate6_21
    · exact reflectionOrbitCertificate6_22
    · exact reflectionOrbitCertificate6_23
    · exact reflectionOrbitCertificate6_24
    · exact reflectionOrbitCertificate6_25
    · exact reflectionOrbitCertificate6_26
    · exact reflectionOrbitCertificate6_27
    · exact reflectionOrbitCertificate6_28
    · exact reflectionOrbitCertificate6_29
    · exact reflectionOrbitCertificate6_30
    · exact reflectionOrbitCertificate6_31
    · exact reflectionOrbitCertificate6_32
    · exact reflectionOrbitCertificate6_33
    · exact reflectionOrbitCertificate6_34
    · exact reflectionOrbitCertificate6_35
  have hm : j.val ∈ List.range' (j.val / 21 * 21) 21 := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp hc j.val hm
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact h

#print axioms reflectionOrbitCertificate6
end HodgeLean.Foundations.Program.G34Native
