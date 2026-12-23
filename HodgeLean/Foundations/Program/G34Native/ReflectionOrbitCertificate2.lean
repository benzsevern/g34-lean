module

public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate1

@[expose] public section

/-! # Integer reflection certificate 3 -/
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
namespace HodgeLean.Foundations.Program.G34Native

/-- Indices of the images under printed reflection 3.
Source: G34 v1.5, Appendix A, reflection formula; verified by the integer identity below. -/
def reflectionOrbitTransitionBlocks2 : Array (Array Nat) := #[
  #[2, 1, 0, 3, 4, 29, 34, 37, 8, 47, 52, 11, 57, 64, 68, 75, 82, 17, 88, 94, 20, 105, 109, 111, 117, 124, 129],
  #[42, 28, 5, 30, 31, 146, 148, 6, 160, 36, 7, 38, 167, 177, 154, 27, 186, 85, 193, 46, 9, 206, 213, 216, 51, 10, 226],
  #[54, 234, 74, 12, 245, 249, 252, 61, 62, 183, 13, 65, 267, 76, 14, 275, 271, 71, 72, 156, 56, 15, 67, 125, 300, 255, 210],
  #[81, 16, 315, 319, 44, 86, 170, 18, 112, 90, 324, 281, 93, 19, 102, 340, 97, 98, 325, 353, 358, 95, 361, 365, 21, 106, 107],
  #[108, 22, 376, 23, 89, 327, 382, 115, 116, 24, 394, 397, 120, 399, 122, 403, 25, 77, 409, 411, 128, 26, 130, 260, 132, 133, 418],
  #[420, 136, 424, 427, 139, 336, 141, 433, 434, 438, 416, 32, 448, 33, 149, 450, 458, 443, 153, 41, 412, 73, 157, 158, 333, 35, 161],
  #[162, 470, 329, 323, 166, 39, 204, 169, 87, 373, 172, 472, 174, 486, 176, 40, 491, 179, 180, 181, 464, 63, 483, 185, 43, 187, 410],
  #[508, 430, 191, 192, 45, 194, 391, 196, 197, 429, 523, 479, 201, 241, 278, 168, 205, 48, 482, 208, 209, 80, 211, 527, 49, 214, 215],
  #[50, 217, 218, 547, 285, 550, 242, 223, 224, 225, 53, 227, 228, 268, 230, 231, 554, 233, 55, 401, 287, 561, 502, 290, 240, 202, 222],
  #[522, 570, 58, 246, 572, 574, 59, 272, 251, 60, 341, 254, 79, 256, 530, 469, 544, 131, 261, 262, 496, 414, 584, 266, 66, 229, 292],
  #[270, 70, 250, 590, 407, 69, 595, 556, 203, 279, 280, 92, 587, 597, 568, 220, 286, 236, 310, 601, 239, 607, 269, 293, 294, 381, 296],
  #[589, 613, 616, 78, 618, 512, 580, 620, 537, 306, 342, 384, 592, 288, 481, 312, 344, 314, 83, 628, 317, 318, 84, 541, 321, 630, 165],
  #[91, 99, 385, 113, 348, 164, 596, 331, 332, 159, 334, 359, 140, 380, 551, 339, 96, 253, 307, 525, 313, 345, 402, 347, 328, 417, 350],
  #[351, 352, 100, 354, 355, 356, 357, 101, 335, 528, 103, 362, 476, 643, 104, 650, 367, 445, 369, 562, 654, 372, 171, 374, 383, 110, 506],
  #[453, 379, 337, 295, 114, 375, 308, 326, 662, 387, 388, 609, 533, 195, 392, 406, 118, 395, 396, 119, 398, 121, 400, 235, 346, 123, 672],
  #[405, 393, 274, 599, 126, 188, 127, 155, 413, 264, 415, 145, 349, 134, 678, 135, 602, 422, 674, 137, 425, 426, 138, 581, 198, 190, 431],
  #[691, 142, 143, 614, 436, 694, 144, 439, 684, 441, 442, 152, 695, 368, 446, 447, 147, 449, 150, 676, 452, 378, 454, 701, 456, 707, 151],
  #[459, 460, 699, 462, 463, 182, 465, 466, 507, 468, 258, 163, 471, 173, 490, 714, 647, 363, 477, 478, 200, 480, 311, 207, 184, 717, 624],
  #[175, 487, 488, 489, 473, 178, 492, 521, 494, 495, 263, 497, 498, 499, 711, 501, 238, 517, 546, 723, 377, 467, 189, 509, 510, 511, 302],
  #[513, 514, 727, 536, 503, 669, 708, 690, 493, 243, 199, 524, 343, 526, 212, 360, 529, 257, 531, 532, 390, 651, 535, 516, 305, 731, 539],
  #[540, 320, 542, 543, 259, 545, 504, 219, 548, 652, 221, 338, 552, 553, 232, 719, 277, 557, 558, 559, 560, 237, 370, 563, 564, 565, 566],
  #[567, 284, 569, 244, 571, 247, 573, 248, 575, 586, 720, 693, 639, 303, 428, 582, 583, 265, 585, 576, 282, 648, 297, 273, 734, 309, 593],
  #[594, 276, 330, 283, 598, 408, 735, 289, 421, 603, 604, 605, 606, 291, 608, 389, 739, 615, 642, 298, 435, 611, 299, 681, 301, 619, 304],
  #[621, 716, 623, 485, 625, 626, 627, 316, 629, 322, 631, 632, 633, 744, 635, 636, 745, 638, 579, 640, 673, 612, 364, 644, 645, 646, 475],
  #[588, 649, 366, 534, 549, 653, 371, 655, 659, 657, 658, 656, 660, 664, 386, 687, 661, 665, 666, 667, 668, 518, 670, 721, 404, 641, 423],
  #[675, 451, 736, 419, 679, 680, 617, 682, 750, 440, 685, 686, 663, 688, 730, 520, 432, 692, 578, 437, 444, 696, 697, 698, 461, 700, 455],
  #[754, 752, 704, 705, 746, 457, 519, 709, 710, 500, 712, 713, 474, 715, 622, 484, 718, 555, 577, 671, 722, 505, 728, 725, 747, 515, 724],
  #[729, 689, 538, 732, 733, 591, 600, 677, 737, 738, 610, 740, 741, 742, 743, 634, 637, 706, 726, 748, 749, 683, 751, 703, 753, 702, 755]
 ]

/-- Bounded lookup of the image index.
Source: the explicit integer reflection certificate below. -/
def reflectionOrbitTransition2 (j : Nat) : Nat :=
  (reflectionOrbitTransitionBlocks2[j / 27]!)[j % 27]!

/-- Integer identities for orbit entries 0 through 20.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_0 :
    (List.range' 0 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 21 through 41.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_1 :
    (List.range' 21 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 42 through 62.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_2 :
    (List.range' 42 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 63 through 83.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_3 :
    (List.range' 63 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 84 through 104.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_4 :
    (List.range' 84 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 105 through 125.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_5 :
    (List.range' 105 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 126 through 146.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_6 :
    (List.range' 126 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 147 through 167.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_7 :
    (List.range' 147 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 168 through 188.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_8 :
    (List.range' 168 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 189 through 209.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_9 :
    (List.range' 189 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 210 through 230.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_10 :
    (List.range' 210 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 231 through 251.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_11 :
    (List.range' 231 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 252 through 272.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_12 :
    (List.range' 252 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 273 through 293.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_13 :
    (List.range' 273 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 294 through 314.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_14 :
    (List.range' 294 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 315 through 335.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_15 :
    (List.range' 315 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 336 through 356.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_16 :
    (List.range' 336 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 357 through 377.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_17 :
    (List.range' 357 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 378 through 398.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_18 :
    (List.range' 378 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 399 through 419.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_19 :
    (List.range' 399 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 420 through 440.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_20 :
    (List.range' 420 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 441 through 461.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_21 :
    (List.range' 441 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 462 through 482.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_22 :
    (List.range' 462 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 483 through 503.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_23 :
    (List.range' 483 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 504 through 524.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_24 :
    (List.range' 504 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 525 through 545.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_25 :
    (List.range' 525 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 546 through 566.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_26 :
    (List.range' 546 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 567 through 587.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_27 :
    (List.range' 567 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 588 through 608.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_28 :
    (List.range' 588 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 609 through 629.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_29 :
    (List.range' 609 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 630 through 650.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_30 :
    (List.range' 630 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 651 through 671.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_31 :
    (List.range' 651 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 672 through 692.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_32 :
    (List.range' 672 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 693 through 713.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_33 :
    (List.range' 693 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 714 through 734.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_34 :
    (List.range' 714 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 735 through 755.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate2_35 :
    (List.range' 735 21).all (fun j ↦
      decide ((reflectionOrbitTransition2 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- The bounded image and integer reflection equation for each stored vector.
Source: G34 v1.5, Appendix A; the preceding finite integer certificates. -/
theorem reflectionOrbitCertificate2 (j : Fin 756) :
    (reflectionOrbitTransition2 j.val) < 756 ∧
    ∀ k : Fin 6, 3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 j.val))) k =
      reflectionIntegerNumerator 2 ((reflectionOrbitEntry j.val)) k := by
  have hbound : j.val / 21 < 36 := by omega
  have hc : (List.range' (j.val / 21 * 21) 21).all (fun n ↦
      decide ((reflectionOrbitTransition2 n) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition2 n))) k =
          reflectionIntegerNumerator 2 ((reflectionOrbitEntry n)) k)) = true := by
    interval_cases h : j.val / 21
    · exact reflectionOrbitCertificate2_0
    · exact reflectionOrbitCertificate2_1
    · exact reflectionOrbitCertificate2_2
    · exact reflectionOrbitCertificate2_3
    · exact reflectionOrbitCertificate2_4
    · exact reflectionOrbitCertificate2_5
    · exact reflectionOrbitCertificate2_6
    · exact reflectionOrbitCertificate2_7
    · exact reflectionOrbitCertificate2_8
    · exact reflectionOrbitCertificate2_9
    · exact reflectionOrbitCertificate2_10
    · exact reflectionOrbitCertificate2_11
    · exact reflectionOrbitCertificate2_12
    · exact reflectionOrbitCertificate2_13
    · exact reflectionOrbitCertificate2_14
    · exact reflectionOrbitCertificate2_15
    · exact reflectionOrbitCertificate2_16
    · exact reflectionOrbitCertificate2_17
    · exact reflectionOrbitCertificate2_18
    · exact reflectionOrbitCertificate2_19
    · exact reflectionOrbitCertificate2_20
    · exact reflectionOrbitCertificate2_21
    · exact reflectionOrbitCertificate2_22
    · exact reflectionOrbitCertificate2_23
    · exact reflectionOrbitCertificate2_24
    · exact reflectionOrbitCertificate2_25
    · exact reflectionOrbitCertificate2_26
    · exact reflectionOrbitCertificate2_27
    · exact reflectionOrbitCertificate2_28
    · exact reflectionOrbitCertificate2_29
    · exact reflectionOrbitCertificate2_30
    · exact reflectionOrbitCertificate2_31
    · exact reflectionOrbitCertificate2_32
    · exact reflectionOrbitCertificate2_33
    · exact reflectionOrbitCertificate2_34
    · exact reflectionOrbitCertificate2_35
  have hm : j.val ∈ List.range' (j.val / 21 * 21) 21 := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp hc j.val hm
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact h

#print axioms reflectionOrbitCertificate2
end HodgeLean.Foundations.Program.G34Native
