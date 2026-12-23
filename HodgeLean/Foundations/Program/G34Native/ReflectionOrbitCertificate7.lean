module

public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate6

@[expose] public section

/-! # Integer reflection certificate 8 -/
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
namespace HodgeLean.Foundations.Program.G34Native

/-- Indices of the images under printed reflection 8.
Source: G34 v1.5, Appendix A, reflection formula; verified by the integer identity below. -/
def reflectionOrbitTransitionBlocks7 : Array (Array Nat) := #[
  #[6, 1, 16, 22, 26, 32, 0, 7, 8, 9, 10, 11, 60, 13, 72, 78, 2, 84, 18, 97, 101, 21, 3, 87, 120, 25, 4],
  #[130, 28, 138, 142, 144, 5, 33, 82, 147, 164, 169, 38, 39, 179, 41, 42, 189, 44, 197, 195, 181, 208, 49, 220, 70, 223, 228],
  #[54, 127, 159, 243, 246, 251, 12, 253, 259, 63, 217, 65, 203, 67, 68, 278, 51, 283, 14, 285, 291, 165, 293, 296, 15, 107, 80],
  #[81, 34, 301, 17, 194, 276, 23, 158, 89, 90, 91, 332, 93, 94, 277, 96, 19, 343, 350, 100, 20, 268, 163, 367, 209, 106, 79],
  #[342, 109, 378, 383, 157, 162, 207, 115, 154, 117, 274, 119, 24, 234, 122, 405, 400, 125, 126, 55, 384, 129, 27, 131, 132, 133, 134],
  #[135, 136, 137, 29, 404, 140, 432, 30, 436, 31, 439, 427, 35, 452, 149, 150, 161, 152, 153, 116, 312, 216, 112, 88, 56, 467, 151],
  #[113, 103, 36, 75, 474, 477, 168, 37, 375, 315, 172, 173, 174, 352, 424, 177, 239, 40, 493, 47, 182, 497, 498, 185, 503, 505, 339],
  #[43, 509, 515, 519, 193, 85, 46, 238, 45, 446, 337, 200, 232, 202, 66, 531, 533, 206, 114, 48, 105, 294, 340, 212, 279, 214, 215],
  #[156, 64, 496, 549, 50, 357, 222, 52, 224, 485, 226, 385, 53, 556, 230, 231, 201, 233, 121, 396, 282, 317, 196, 178, 311, 564, 565],
  #[57, 571, 245, 58, 428, 248, 249, 545, 59, 522, 61, 284, 255, 579, 581, 258, 62, 582, 261, 262, 263, 394, 265, 266, 275, 102, 269],
  #[270, 271, 272, 592, 118, 267, 86, 95, 69, 213, 555, 281, 236, 71, 254, 73, 584, 600, 318, 603, 437, 74, 608, 76, 210, 295, 77],
  #[611, 606, 309, 323, 83, 371, 372, 304, 305, 306, 307, 308, 299, 310, 240, 155, 380, 314, 171, 619, 237, 288, 319, 320, 321, 322, 300],
  #[465, 325, 326, 327, 617, 329, 635, 637, 92, 607, 334, 335, 447, 199, 338, 188, 211, 341, 108, 98, 523, 641, 346, 402, 591, 645, 99],
  #[479, 175, 535, 354, 355, 356, 221, 358, 559, 360, 588, 362, 471, 644, 365, 387, 104, 652, 369, 370, 302, 303, 618, 374, 170, 578, 536],
  #[110, 443, 313, 657, 659, 111, 128, 227, 386, 366, 388, 389, 390, 391, 464, 666, 264, 409, 235, 583, 398, 411, 124, 401, 347, 403, 139],
  #[123, 406, 414, 408, 395, 410, 399, 412, 413, 407, 415, 416, 417, 460, 419, 679, 569, 422, 423, 176, 425, 426, 146, 247, 429, 430, 431],
  #[141, 433, 434, 589, 143, 290, 438, 145, 440, 441, 442, 379, 688, 547, 198, 336, 507, 702, 704, 451, 148, 693, 454, 455, 456, 468, 458],
  #[469, 418, 461, 462, 463, 392, 324, 551, 160, 457, 459, 648, 363, 712, 660, 166, 475, 476, 167, 478, 351, 480, 481, 656, 483, 560, 225],
  #[486, 534, 488, 674, 490, 694, 562, 180, 720, 495, 218, 183, 184, 499, 500, 501, 502, 186, 524, 187, 724, 448, 517, 190, 520, 699, 726],
  #[513, 706, 191, 728, 508, 729, 192, 510, 521, 252, 344, 504, 525, 526, 566, 718, 529, 572, 204, 661, 205, 487, 353, 377, 598, 638, 541],
  #[540, 539, 542, 543, 544, 250, 546, 445, 663, 219, 550, 466, 552, 553, 554, 280, 229, 647, 558, 359, 484, 561, 492, 622, 241, 242, 527],
  #[567, 568, 421, 570, 244, 530, 689, 625, 575, 585, 577, 376, 256, 580, 257, 260, 397, 286, 576, 586, 735, 361, 435, 616, 348, 273, 678],
  #[594, 595, 596, 597, 537, 629, 287, 601, 602, 289, 736, 605, 298, 333, 292, 737, 610, 297, 655, 613, 615, 614, 590, 328, 373, 316, 743],
  #[621, 563, 623, 624, 574, 626, 627, 628, 599, 646, 631, 632, 633, 634, 330, 636, 331, 538, 639, 640, 345, 642, 643, 364, 349, 630, 557],
  #[470, 649, 650, 651, 368, 739, 747, 612, 482, 381, 658, 382, 473, 532, 700, 548, 664, 665, 393, 667, 668, 669, 670, 671, 672, 673, 489],
  #[683, 741, 677, 593, 420, 680, 734, 682, 675, 740, 685, 686, 687, 444, 573, 690, 691, 692, 453, 491, 695, 696, 697, 698, 511, 662, 753],
  #[449, 703, 450, 705, 514, 707, 708, 711, 710, 709, 472, 713, 714, 744, 716, 717, 528, 719, 494, 742, 722, 723, 506, 725, 512, 727, 516],
  #[518, 730, 731, 732, 733, 681, 587, 604, 609, 738, 653, 684, 676, 721, 620, 715, 745, 746, 654, 748, 749, 750, 752, 751, 701, 754, 755]
 ]

/-- Bounded lookup of the image index.
Source: the explicit integer reflection certificate below. -/
def reflectionOrbitTransition7 (j : Nat) : Nat :=
  (reflectionOrbitTransitionBlocks7[j / 27]!)[j % 27]!

/-- Integer identities for orbit entries 0 through 20.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_0 :
    (List.range' 0 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 21 through 41.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_1 :
    (List.range' 21 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 42 through 62.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_2 :
    (List.range' 42 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 63 through 83.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_3 :
    (List.range' 63 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 84 through 104.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_4 :
    (List.range' 84 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 105 through 125.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_5 :
    (List.range' 105 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 126 through 146.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_6 :
    (List.range' 126 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 147 through 167.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_7 :
    (List.range' 147 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 168 through 188.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_8 :
    (List.range' 168 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 189 through 209.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_9 :
    (List.range' 189 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 210 through 230.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_10 :
    (List.range' 210 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 231 through 251.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_11 :
    (List.range' 231 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 252 through 272.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_12 :
    (List.range' 252 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 273 through 293.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_13 :
    (List.range' 273 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 294 through 314.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_14 :
    (List.range' 294 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 315 through 335.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_15 :
    (List.range' 315 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 336 through 356.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_16 :
    (List.range' 336 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 357 through 377.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_17 :
    (List.range' 357 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 378 through 398.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_18 :
    (List.range' 378 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 399 through 419.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_19 :
    (List.range' 399 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 420 through 440.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_20 :
    (List.range' 420 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 441 through 461.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_21 :
    (List.range' 441 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 462 through 482.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_22 :
    (List.range' 462 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 483 through 503.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_23 :
    (List.range' 483 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 504 through 524.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_24 :
    (List.range' 504 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 525 through 545.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_25 :
    (List.range' 525 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 546 through 566.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_26 :
    (List.range' 546 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 567 through 587.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_27 :
    (List.range' 567 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 588 through 608.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_28 :
    (List.range' 588 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 609 through 629.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_29 :
    (List.range' 609 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 630 through 650.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_30 :
    (List.range' 630 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 651 through 671.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_31 :
    (List.range' 651 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 672 through 692.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_32 :
    (List.range' 672 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 693 through 713.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_33 :
    (List.range' 693 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 714 through 734.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_34 :
    (List.range' 714 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 735 through 755.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate7_35 :
    (List.range' 735 21).all (fun j ↦
      decide ((reflectionOrbitTransition7 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- The bounded image and integer reflection equation for each stored vector.
Source: G34 v1.5, Appendix A; the preceding finite integer certificates. -/
theorem reflectionOrbitCertificate7 (j : Fin 756) :
    (reflectionOrbitTransition7 j.val) < 756 ∧
    ∀ k : Fin 6, 3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 j.val))) k =
      reflectionIntegerNumerator 7 ((reflectionOrbitEntry j.val)) k := by
  have hbound : j.val / 21 < 36 := by omega
  have hc : (List.range' (j.val / 21 * 21) 21).all (fun n ↦
      decide ((reflectionOrbitTransition7 n) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition7 n))) k =
          reflectionIntegerNumerator 7 ((reflectionOrbitEntry n)) k)) = true := by
    interval_cases h : j.val / 21
    · exact reflectionOrbitCertificate7_0
    · exact reflectionOrbitCertificate7_1
    · exact reflectionOrbitCertificate7_2
    · exact reflectionOrbitCertificate7_3
    · exact reflectionOrbitCertificate7_4
    · exact reflectionOrbitCertificate7_5
    · exact reflectionOrbitCertificate7_6
    · exact reflectionOrbitCertificate7_7
    · exact reflectionOrbitCertificate7_8
    · exact reflectionOrbitCertificate7_9
    · exact reflectionOrbitCertificate7_10
    · exact reflectionOrbitCertificate7_11
    · exact reflectionOrbitCertificate7_12
    · exact reflectionOrbitCertificate7_13
    · exact reflectionOrbitCertificate7_14
    · exact reflectionOrbitCertificate7_15
    · exact reflectionOrbitCertificate7_16
    · exact reflectionOrbitCertificate7_17
    · exact reflectionOrbitCertificate7_18
    · exact reflectionOrbitCertificate7_19
    · exact reflectionOrbitCertificate7_20
    · exact reflectionOrbitCertificate7_21
    · exact reflectionOrbitCertificate7_22
    · exact reflectionOrbitCertificate7_23
    · exact reflectionOrbitCertificate7_24
    · exact reflectionOrbitCertificate7_25
    · exact reflectionOrbitCertificate7_26
    · exact reflectionOrbitCertificate7_27
    · exact reflectionOrbitCertificate7_28
    · exact reflectionOrbitCertificate7_29
    · exact reflectionOrbitCertificate7_30
    · exact reflectionOrbitCertificate7_31
    · exact reflectionOrbitCertificate7_32
    · exact reflectionOrbitCertificate7_33
    · exact reflectionOrbitCertificate7_34
    · exact reflectionOrbitCertificate7_35
  have hm : j.val ∈ List.range' (j.val / 21 * 21) 21 := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp hc j.val hm
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact h

#print axioms reflectionOrbitCertificate7
end HodgeLean.Foundations.Program.G34Native
