module

public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate3

@[expose] public section

/-! # Integer reflection certificate 5 -/
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
namespace HodgeLean.Foundations.Program.G34Native

/-- Indices of the images under printed reflection 5.
Source: G34 v1.5, Appendix A, reflection formula; verified by the integer identity below. -/
def reflectionOrbitTransitionBlocks4 : Array (Array Nat) := #[
  #[4, 10, 2, 3, 0, 31, 26, 7, 42, 9, 1, 11, 59, 65, 14, 77, 16, 85, 90, 95, 20, 106, 22, 113, 51, 125, 6],
  #[27, 135, 29, 30, 5, 144, 33, 155, 35, 163, 166, 173, 172, 178, 132, 8, 188, 44, 45, 118, 201, 207, 214, 218, 24, 52, 227],
  #[131, 161, 238, 242, 58, 12, 251, 61, 62, 262, 64, 13, 66, 122, 270, 276, 120, 282, 72, 286, 289, 124, 76, 15, 296, 302, 304],
  #[308, 312, 316, 194, 17, 278, 162, 88, 306, 18, 329, 331, 193, 335, 19, 96, 277, 98, 348, 355, 101, 359, 164, 104, 105, 21, 371],
  #[184, 374, 221, 381, 112, 23, 208, 389, 116, 117, 46, 215, 70, 121, 67, 273, 75, 25, 410, 151, 128, 412, 130, 54, 41, 416, 134],
  #[28, 136, 425, 138, 349, 356, 141, 142, 387, 32, 145, 444, 147, 449, 455, 454, 127, 441, 153, 154, 34, 156, 157, 158, 196, 466, 55],
  #[87, 36, 103, 400, 37, 167, 334, 474, 170, 225, 39, 38, 174, 487, 176, 490, 40, 239, 180, 232, 224, 183, 108, 185, 409, 235, 43],
  #[339, 512, 191, 399, 93, 84, 274, 159, 197, 198, 524, 526, 47, 529, 203, 204, 205, 360, 48, 114, 209, 536, 538, 540, 213, 49, 119],
  #[216, 217, 50, 548, 496, 110, 249, 223, 182, 171, 226, 53, 385, 229, 258, 231, 181, 500, 234, 187, 283, 237, 56, 179, 240, 241, 57],
  #[565, 244, 552, 246, 573, 546, 222, 468, 60, 252, 253, 537, 430, 256, 514, 230, 259, 260, 261, 63, 265, 264, 263, 266, 585, 559, 321],
  #[68, 271, 272, 123, 195, 576, 69, 97, 86, 279, 280, 281, 71, 236, 598, 584, 73, 599, 288, 74, 290, 603, 292, 293, 377, 327, 78],
  #[612, 328, 299, 300, 619, 79, 303, 80, 305, 89, 307, 81, 309, 623, 311, 82, 625, 314, 485, 83, 317, 318, 319, 542, 269, 632, 323],
  #[361, 613, 326, 295, 298, 91, 330, 92, 637, 333, 168, 94, 336, 504, 386, 189, 638, 640, 498, 343, 344, 345, 642, 435, 99, 139, 591],
  #[351, 534, 353, 354, 100, 140, 378, 553, 102, 206, 324, 596, 407, 364, 649, 436, 367, 653, 369, 370, 107, 372, 373, 109, 375, 393, 294],
  #[357, 379, 574, 111, 382, 657, 384, 228, 338, 143, 388, 115, 665, 476, 392, 376, 394, 503, 505, 397, 669, 192, 165, 401, 589, 671, 645],
  #[592, 550, 363, 597, 186, 126, 519, 129, 413, 471, 415, 133, 417, 675, 636, 420, 510, 440, 686, 424, 137, 580, 688, 689, 668, 255, 643],
  #[432, 692, 434, 347, 366, 437, 695, 439, 422, 152, 442, 443, 146, 445, 446, 447, 700, 148, 450, 670, 702, 453, 150, 149, 456, 545, 708],
  #[459, 683, 680, 462, 475, 464, 588, 160, 551, 250, 469, 470, 414, 472, 491, 169, 463, 391, 477, 481, 479, 570, 478, 528, 483, 492, 315],
  #[486, 175, 673, 489, 177, 473, 484, 493, 494, 495, 220, 497, 342, 499, 233, 521, 601, 395, 337, 396, 506, 662, 508, 726, 421, 511, 190],
  #[513, 257, 515, 620, 517, 518, 411, 569, 501, 522, 523, 199, 575, 200, 527, 482, 202, 530, 531, 532, 533, 352, 535, 210, 254, 211, 539],
  #[212, 541, 320, 543, 732, 457, 248, 547, 219, 663, 406, 467, 245, 358, 554, 555, 556, 557, 577, 268, 562, 733, 560, 563, 564, 243, 566],
  #[567, 568, 520, 480, 571, 572, 247, 380, 525, 275, 558, 666, 579, 426, 706, 582, 583, 285, 267, 595, 587, 465, 402, 721, 350, 405, 593],
  #[594, 586, 362, 408, 284, 287, 629, 502, 602, 291, 604, 605, 617, 607, 608, 609, 687, 655, 297, 325, 614, 615, 742, 606, 618, 301, 516],
  #[621, 622, 310, 628, 313, 626, 634, 624, 600, 630, 631, 322, 633, 627, 635, 419, 332, 340, 725, 341, 641, 346, 431, 644, 404, 646, 647],
  #[648, 365, 650, 651, 739, 368, 654, 611, 718, 383, 658, 659, 694, 661, 507, 549, 748, 390, 578, 667, 429, 398, 451, 403, 672, 488, 674],
  #[418, 676, 738, 678, 679, 461, 681, 682, 460, 684, 685, 423, 610, 427, 428, 690, 749, 433, 693, 660, 438, 696, 697, 703, 699, 448, 701],
  #[452, 698, 704, 719, 581, 707, 458, 709, 710, 711, 712, 716, 714, 715, 713, 717, 656, 705, 720, 590, 722, 723, 724, 639, 509, 755, 743],
  #[729, 746, 731, 544, 561, 734, 735, 736, 737, 677, 652, 740, 741, 616, 728, 744, 745, 730, 747, 664, 691, 750, 751, 752, 753, 754, 727]
 ]

/-- Bounded lookup of the image index.
Source: the explicit integer reflection certificate below. -/
def reflectionOrbitTransition4 (j : Nat) : Nat :=
  (reflectionOrbitTransitionBlocks4[j / 27]!)[j % 27]!

/-- Integer identities for orbit entries 0 through 20.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_0 :
    (List.range' 0 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 21 through 41.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_1 :
    (List.range' 21 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 42 through 62.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_2 :
    (List.range' 42 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 63 through 83.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_3 :
    (List.range' 63 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 84 through 104.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_4 :
    (List.range' 84 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 105 through 125.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_5 :
    (List.range' 105 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 126 through 146.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_6 :
    (List.range' 126 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 147 through 167.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_7 :
    (List.range' 147 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 168 through 188.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_8 :
    (List.range' 168 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 189 through 209.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_9 :
    (List.range' 189 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 210 through 230.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_10 :
    (List.range' 210 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 231 through 251.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_11 :
    (List.range' 231 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 252 through 272.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_12 :
    (List.range' 252 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 273 through 293.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_13 :
    (List.range' 273 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 294 through 314.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_14 :
    (List.range' 294 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 315 through 335.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_15 :
    (List.range' 315 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 336 through 356.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_16 :
    (List.range' 336 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 357 through 377.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_17 :
    (List.range' 357 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 378 through 398.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_18 :
    (List.range' 378 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 399 through 419.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_19 :
    (List.range' 399 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 420 through 440.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_20 :
    (List.range' 420 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 441 through 461.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_21 :
    (List.range' 441 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 462 through 482.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_22 :
    (List.range' 462 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 483 through 503.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_23 :
    (List.range' 483 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 504 through 524.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_24 :
    (List.range' 504 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 525 through 545.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_25 :
    (List.range' 525 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 546 through 566.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_26 :
    (List.range' 546 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 567 through 587.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_27 :
    (List.range' 567 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 588 through 608.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_28 :
    (List.range' 588 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 609 through 629.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_29 :
    (List.range' 609 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 630 through 650.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_30 :
    (List.range' 630 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 651 through 671.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_31 :
    (List.range' 651 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 672 through 692.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_32 :
    (List.range' 672 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 693 through 713.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_33 :
    (List.range' 693 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 714 through 734.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_34 :
    (List.range' 714 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 735 through 755.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate4_35 :
    (List.range' 735 21).all (fun j ↦
      decide ((reflectionOrbitTransition4 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- The bounded image and integer reflection equation for each stored vector.
Source: G34 v1.5, Appendix A; the preceding finite integer certificates. -/
theorem reflectionOrbitCertificate4 (j : Fin 756) :
    (reflectionOrbitTransition4 j.val) < 756 ∧
    ∀ k : Fin 6, 3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 j.val))) k =
      reflectionIntegerNumerator 4 ((reflectionOrbitEntry j.val)) k := by
  have hbound : j.val / 21 < 36 := by omega
  have hc : (List.range' (j.val / 21 * 21) 21).all (fun n ↦
      decide ((reflectionOrbitTransition4 n) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition4 n))) k =
          reflectionIntegerNumerator 4 ((reflectionOrbitEntry n)) k)) = true := by
    interval_cases h : j.val / 21
    · exact reflectionOrbitCertificate4_0
    · exact reflectionOrbitCertificate4_1
    · exact reflectionOrbitCertificate4_2
    · exact reflectionOrbitCertificate4_3
    · exact reflectionOrbitCertificate4_4
    · exact reflectionOrbitCertificate4_5
    · exact reflectionOrbitCertificate4_6
    · exact reflectionOrbitCertificate4_7
    · exact reflectionOrbitCertificate4_8
    · exact reflectionOrbitCertificate4_9
    · exact reflectionOrbitCertificate4_10
    · exact reflectionOrbitCertificate4_11
    · exact reflectionOrbitCertificate4_12
    · exact reflectionOrbitCertificate4_13
    · exact reflectionOrbitCertificate4_14
    · exact reflectionOrbitCertificate4_15
    · exact reflectionOrbitCertificate4_16
    · exact reflectionOrbitCertificate4_17
    · exact reflectionOrbitCertificate4_18
    · exact reflectionOrbitCertificate4_19
    · exact reflectionOrbitCertificate4_20
    · exact reflectionOrbitCertificate4_21
    · exact reflectionOrbitCertificate4_22
    · exact reflectionOrbitCertificate4_23
    · exact reflectionOrbitCertificate4_24
    · exact reflectionOrbitCertificate4_25
    · exact reflectionOrbitCertificate4_26
    · exact reflectionOrbitCertificate4_27
    · exact reflectionOrbitCertificate4_28
    · exact reflectionOrbitCertificate4_29
    · exact reflectionOrbitCertificate4_30
    · exact reflectionOrbitCertificate4_31
    · exact reflectionOrbitCertificate4_32
    · exact reflectionOrbitCertificate4_33
    · exact reflectionOrbitCertificate4_34
    · exact reflectionOrbitCertificate4_35
  have hm : j.val ∈ List.range' (j.val / 21 * 21) 21 := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp hc j.val hm
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact h

#print axioms reflectionOrbitCertificate4
end HodgeLean.Foundations.Program.G34Native
