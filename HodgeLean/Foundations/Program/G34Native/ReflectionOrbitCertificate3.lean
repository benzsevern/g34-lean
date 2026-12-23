module

public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate2

@[expose] public section

/-! # Integer reflection certificate 4 -/
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
namespace HodgeLean.Foundations.Program.G34Native

/-- Indices of the images under printed reflection 4.
Source: G34 v1.5, Appendix A, reflection formula; verified by the integer identity below. -/
def reflectionOrbitTransitionBlocks3 : Array (Array Nat) := #[
  #[3, 9, 2, 0, 4, 30, 22, 38, 8, 1, 10, 42, 58, 49, 69, 76, 16, 17, 89, 46, 20, 67, 6, 112, 118, 122, 26],
  #[27, 134, 29, 5, 31, 142, 149, 154, 35, 48, 37, 7, 174, 71, 109, 11, 187, 44, 194, 19, 47, 36, 13, 217, 95, 201, 163],
  #[54, 235, 237, 241, 12, 59, 246, 247, 257, 261, 220, 265, 66, 21, 168, 14, 277, 40, 278, 279, 288, 105, 15, 77, 293, 294, 80],
  #[307, 116, 311, 84, 197, 86, 157, 111, 18, 327, 326, 92, 319, 94, 51, 215, 195, 199, 347, 354, 101, 102, 228, 273, 75, 125, 210],
  #[108, 41, 198, 88, 23, 113, 385, 281, 82, 335, 24, 119, 274, 395, 25, 123, 124, 106, 401, 396, 184, 132, 130, 413, 129, 133, 28],
  #[135, 416, 419, 138, 139, 429, 141, 32, 435, 144, 145, 443, 147, 148, 33, 456, 339, 433, 153, 34, 155, 156, 87, 383, 317, 180, 188],
  #[162, 53, 208, 209, 472, 167, 68, 169, 170, 205, 172, 173, 39, 280, 219, 177, 492, 283, 160, 181, 495, 183, 128, 500, 186, 43, 161],
  #[505, 506, 191, 517, 193, 45, 97, 196, 85, 110, 98, 525, 52, 245, 203, 275, 171, 206, 227, 164, 165, 107, 211, 266, 285, 263, 96],
  #[216, 50, 218, 176, 64, 221, 552, 232, 224, 225, 360, 207, 103, 471, 338, 231, 223, 233, 409, 55, 560, 56, 238, 562, 301, 57, 242],
  #[564, 468, 202, 60, 61, 575, 529, 250, 251, 252, 428, 254, 255, 256, 62, 521, 581, 260, 63, 262, 214, 559, 65, 212, 531, 268, 369],
  #[586, 476, 480, 104, 120, 204, 276, 70, 72, 73, 175, 115, 484, 179, 284, 213, 286, 287, 74, 289, 599, 318, 292, 78, 79, 306, 296],
  #[297, 614, 299, 300, 240, 569, 598, 602, 305, 295, 81, 308, 309, 561, 83, 312, 351, 314, 533, 316, 159, 291, 93, 543, 321, 631, 323],
  #[382, 325, 91, 90, 328, 329, 330, 609, 332, 333, 595, 117, 376, 343, 230, 151, 340, 544, 342, 337, 344, 345, 346, 99, 387, 644, 402],
  #[313, 555, 353, 100, 355, 550, 357, 415, 394, 226, 361, 362, 556, 645, 451, 591, 592, 593, 269, 408, 421, 537, 373, 412, 375, 336, 520],
  #[446, 427, 479, 381, 324, 158, 498, 114, 501, 348, 596, 389, 481, 391, 392, 393, 359, 121, 127, 638, 398, 399, 400, 126, 350, 670, 404],
  #[405, 668, 407, 370, 234, 410, 411, 374, 131, 414, 358, 136, 417, 418, 137, 675, 371, 422, 685, 549, 610, 568, 379, 253, 140, 690, 672],
  #[432, 152, 613, 143, 589, 629, 441, 439, 696, 438, 442, 146, 444, 445, 378, 578, 459, 701, 450, 365, 452, 453, 454, 455, 150, 571, 458],
  #[448, 460, 710, 475, 463, 464, 659, 466, 493, 244, 507, 528, 229, 166, 587, 712, 462, 271, 477, 624, 380, 272, 390, 482, 483, 282, 485],
  #[486, 487, 488, 489, 717, 491, 178, 467, 494, 182, 496, 497, 384, 577, 185, 386, 623, 503, 504, 189, 190, 469, 519, 724, 536, 511, 512],
  #[727, 514, 515, 516, 192, 518, 508, 377, 258, 522, 523, 524, 200, 546, 527, 470, 249, 530, 267, 532, 315, 534, 535, 510, 372, 583, 539],
  #[540, 541, 542, 320, 341, 545, 526, 547, 548, 424, 356, 551, 222, 553, 554, 352, 363, 557, 558, 264, 236, 310, 239, 563, 243, 565, 566],
  #[567, 426, 302, 570, 457, 572, 573, 574, 248, 576, 499, 447, 579, 580, 259, 582, 538, 584, 585, 270, 473, 588, 436, 676, 366, 367, 368],
  #[673, 334, 388, 597, 303, 290, 600, 733, 304, 603, 604, 677, 615, 607, 608, 331, 425, 611, 734, 434, 298, 606, 741, 617, 618, 619, 654],
  #[691, 622, 502, 478, 625, 634, 627, 665, 437, 630, 322, 632, 664, 626, 635, 687, 737, 397, 667, 746, 641, 650, 643, 349, 364, 646, 647],
  #[718, 671, 642, 705, 678, 653, 620, 681, 656, 657, 716, 465, 735, 661, 662, 663, 633, 628, 666, 639, 406, 722, 403, 649, 431, 594, 674],
  #[420, 590, 605, 652, 683, 680, 655, 682, 679, 684, 423, 686, 636, 688, 689, 430, 621, 695, 693, 694, 692, 440, 703, 698, 699, 700, 449],
  #[753, 697, 704, 651, 706, 707, 723, 709, 461, 711, 474, 713, 714, 715, 658, 490, 648, 719, 720, 721, 669, 708, 509, 725, 726, 513, 728],
  #[729, 732, 731, 730, 601, 612, 660, 736, 637, 738, 739, 740, 616, 742, 747, 744, 745, 640, 743, 748, 749, 750, 751, 752, 702, 754, 755]
 ]

/-- Bounded lookup of the image index.
Source: the explicit integer reflection certificate below. -/
def reflectionOrbitTransition3 (j : Nat) : Nat :=
  (reflectionOrbitTransitionBlocks3[j / 27]!)[j % 27]!

/-- Integer identities for orbit entries 0 through 20.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_0 :
    (List.range' 0 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 21 through 41.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_1 :
    (List.range' 21 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 42 through 62.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_2 :
    (List.range' 42 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 63 through 83.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_3 :
    (List.range' 63 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 84 through 104.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_4 :
    (List.range' 84 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 105 through 125.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_5 :
    (List.range' 105 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 126 through 146.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_6 :
    (List.range' 126 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 147 through 167.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_7 :
    (List.range' 147 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 168 through 188.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_8 :
    (List.range' 168 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 189 through 209.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_9 :
    (List.range' 189 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 210 through 230.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_10 :
    (List.range' 210 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 231 through 251.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_11 :
    (List.range' 231 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 252 through 272.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_12 :
    (List.range' 252 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 273 through 293.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_13 :
    (List.range' 273 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 294 through 314.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_14 :
    (List.range' 294 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 315 through 335.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_15 :
    (List.range' 315 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 336 through 356.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_16 :
    (List.range' 336 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 357 through 377.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_17 :
    (List.range' 357 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 378 through 398.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_18 :
    (List.range' 378 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 399 through 419.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_19 :
    (List.range' 399 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 420 through 440.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_20 :
    (List.range' 420 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 441 through 461.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_21 :
    (List.range' 441 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 462 through 482.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_22 :
    (List.range' 462 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 483 through 503.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_23 :
    (List.range' 483 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 504 through 524.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_24 :
    (List.range' 504 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 525 through 545.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_25 :
    (List.range' 525 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 546 through 566.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_26 :
    (List.range' 546 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 567 through 587.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_27 :
    (List.range' 567 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 588 through 608.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_28 :
    (List.range' 588 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 609 through 629.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_29 :
    (List.range' 609 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 630 through 650.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_30 :
    (List.range' 630 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 651 through 671.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_31 :
    (List.range' 651 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 672 through 692.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_32 :
    (List.range' 672 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 693 through 713.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_33 :
    (List.range' 693 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 714 through 734.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_34 :
    (List.range' 714 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 735 through 755.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate3_35 :
    (List.range' 735 21).all (fun j ↦
      decide ((reflectionOrbitTransition3 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- The bounded image and integer reflection equation for each stored vector.
Source: G34 v1.5, Appendix A; the preceding finite integer certificates. -/
theorem reflectionOrbitCertificate3 (j : Fin 756) :
    (reflectionOrbitTransition3 j.val) < 756 ∧
    ∀ k : Fin 6, 3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 j.val))) k =
      reflectionIntegerNumerator 3 ((reflectionOrbitEntry j.val)) k := by
  have hbound : j.val / 21 < 36 := by omega
  have hc : (List.range' (j.val / 21 * 21) 21).all (fun n ↦
      decide ((reflectionOrbitTransition3 n) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition3 n))) k =
          reflectionIntegerNumerator 3 ((reflectionOrbitEntry n)) k)) = true := by
    interval_cases h : j.val / 21
    · exact reflectionOrbitCertificate3_0
    · exact reflectionOrbitCertificate3_1
    · exact reflectionOrbitCertificate3_2
    · exact reflectionOrbitCertificate3_3
    · exact reflectionOrbitCertificate3_4
    · exact reflectionOrbitCertificate3_5
    · exact reflectionOrbitCertificate3_6
    · exact reflectionOrbitCertificate3_7
    · exact reflectionOrbitCertificate3_8
    · exact reflectionOrbitCertificate3_9
    · exact reflectionOrbitCertificate3_10
    · exact reflectionOrbitCertificate3_11
    · exact reflectionOrbitCertificate3_12
    · exact reflectionOrbitCertificate3_13
    · exact reflectionOrbitCertificate3_14
    · exact reflectionOrbitCertificate3_15
    · exact reflectionOrbitCertificate3_16
    · exact reflectionOrbitCertificate3_17
    · exact reflectionOrbitCertificate3_18
    · exact reflectionOrbitCertificate3_19
    · exact reflectionOrbitCertificate3_20
    · exact reflectionOrbitCertificate3_21
    · exact reflectionOrbitCertificate3_22
    · exact reflectionOrbitCertificate3_23
    · exact reflectionOrbitCertificate3_24
    · exact reflectionOrbitCertificate3_25
    · exact reflectionOrbitCertificate3_26
    · exact reflectionOrbitCertificate3_27
    · exact reflectionOrbitCertificate3_28
    · exact reflectionOrbitCertificate3_29
    · exact reflectionOrbitCertificate3_30
    · exact reflectionOrbitCertificate3_31
    · exact reflectionOrbitCertificate3_32
    · exact reflectionOrbitCertificate3_33
    · exact reflectionOrbitCertificate3_34
    · exact reflectionOrbitCertificate3_35
  have hm : j.val ∈ List.range' (j.val / 21 * 21) 21 := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp hc j.val hm
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact h

#print axioms reflectionOrbitCertificate3
end HodgeLean.Foundations.Program.G34Native
