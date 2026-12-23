module

public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate8

@[expose] public section

/-! # Integer reflection certificate 10 -/
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
namespace HodgeLean.Foundations.Program.G34Native

/-- Indices of the images under printed reflection 10.
Source: G34 v1.5, Appendix A, reflection formula; verified by the integer identity below. -/
def reflectionOrbitTransitionBlocks9 : Array (Array Nat) := #[
  #[7, 14, 18, 23, 4, 33, 6, 0, 45, 50, 10, 26, 62, 66, 1, 80, 16, 87, 2, 99, 103, 107, 84, 3, 122, 127, 11],
  #[132, 104, 140, 110, 31, 32, 5, 158, 161, 67, 88, 112, 39, 151, 41, 42, 191, 44, 8, 200, 204, 210, 49, 9, 163, 224, 230],
  #[232, 55, 205, 57, 215, 59, 254, 61, 12, 264, 250, 65, 13, 36, 68, 217, 101, 258, 72, 181, 74, 206, 76, 298, 78, 79, 15],
  #[311, 169, 318, 22, 321, 322, 17, 37, 89, 90, 91, 288, 154, 337, 338, 257, 344, 346, 19, 357, 70, 360, 20, 28, 105, 143, 21],
  #[159, 375, 30, 111, 38, 113, 114, 237, 116, 117, 396, 119, 120, 400, 24, 123, 359, 178, 126, 25, 128, 129, 130, 286, 27, 364, 219],
  #[135, 144, 299, 138, 378, 29, 302, 404, 106, 136, 441, 447, 179, 336, 198, 150, 40, 152, 153, 93, 155, 156, 157, 34, 108, 160, 35],
  #[269, 51, 164, 165, 166, 478, 216, 82, 170, 281, 384, 173, 485, 488, 273, 467, 125, 147, 410, 73, 182, 235, 233, 185, 186, 187, 188],
  #[510, 513, 43, 506, 193, 194, 195, 500, 197, 149, 199, 46, 201, 530, 203, 47, 56, 75, 248, 300, 255, 48, 247, 212, 480, 541, 58],
  #[168, 69, 218, 134, 220, 221, 222, 223, 52, 225, 226, 282, 228, 466, 53, 231, 54, 184, 559, 183, 532, 115, 238, 239, 240, 340, 266],
  #[568, 542, 245, 246, 211, 207, 494, 64, 577, 252, 426, 60, 209, 256, 96, 71, 284, 260, 409, 262, 263, 63, 582, 242, 272, 268, 162],
  #[464, 588, 267, 176, 497, 275, 276, 277, 545, 279, 280, 171, 227, 283, 259, 531, 131, 287, 92, 605, 606, 307, 292, 329, 323, 295, 437],
  #[297, 77, 137, 208, 332, 141, 454, 328, 305, 622, 291, 308, 309, 373, 81, 475, 313, 314, 315, 316, 317, 83, 383, 320, 85, 86, 294],
  #[633, 380, 600, 608, 304, 293, 636, 331, 301, 333, 334, 411, 148, 94, 95, 521, 241, 341, 533, 343, 97, 403, 98, 525, 386, 355, 523],
  #[391, 352, 353, 354, 349, 356, 100, 648, 124, 102, 361, 555, 415, 133, 365, 432, 367, 460, 369, 611, 387, 372, 310, 374, 109, 376, 377],
  #[139, 379, 325, 658, 660, 319, 172, 661, 348, 371, 663, 389, 607, 351, 392, 667, 394, 395, 118, 540, 538, 399, 121, 414, 402, 345, 142],
  #[673, 406, 407, 408, 261, 180, 335, 557, 413, 401, 363, 416, 417, 676, 419, 680, 501, 683, 615, 534, 425, 253, 452, 564, 429, 430, 443],
  #[366, 693, 434, 492, 436, 296, 438, 439, 653, 145, 442, 431, 444, 445, 446, 146, 448, 449, 640, 547, 427, 453, 303, 455, 706, 632, 507],
  #[597, 368, 461, 462, 474, 270, 465, 229, 177, 468, 469, 470, 471, 713, 574, 463, 312, 476, 477, 167, 479, 213, 481, 490, 483, 575, 174],
  #[486, 592, 175, 589, 482, 613, 435, 493, 249, 576, 543, 274, 498, 499, 196, 421, 709, 690, 519, 526, 192, 458, 508, 509, 189, 511, 512],
  #[190, 514, 520, 708, 727, 518, 504, 515, 339, 544, 350, 724, 347, 505, 552, 551, 529, 202, 285, 236, 342, 424, 550, 546, 558, 398, 539],
  #[397, 214, 244, 496, 522, 278, 536, 451, 548, 549, 535, 528, 527, 553, 554, 362, 718, 412, 537, 234, 560, 561, 674, 563, 428, 565, 566],
  #[567, 243, 569, 570, 571, 572, 669, 473, 484, 495, 251, 672, 668, 580, 581, 265, 583, 584, 585, 586, 587, 271, 489, 590, 591, 487, 593],
  #[594, 646, 596, 459, 598, 685, 326, 601, 602, 603, 604, 289, 290, 390, 327, 738, 740, 370, 621, 491, 614, 423, 651, 617, 618, 634, 662],
  #[612, 306, 623, 624, 659, 626, 637, 715, 629, 630, 631, 457, 324, 619, 635, 330, 627, 638, 639, 450, 641, 642, 643, 644, 645, 595, 647],
  #[358, 699, 726, 616, 741, 440, 654, 655, 656, 657, 381, 625, 382, 385, 620, 388, 735, 665, 666, 393, 579, 573, 670, 671, 578, 405, 562],
  #[675, 418, 677, 705, 679, 420, 700, 682, 422, 684, 599, 686, 687, 703, 689, 503, 747, 692, 433, 694, 751, 696, 697, 702, 649, 681, 725],
  #[698, 688, 704, 678, 456, 707, 516, 502, 721, 711, 712, 472, 714, 628, 716, 717, 556, 719, 720, 710, 722, 723, 524, 701, 650, 517, 728],
  #[730, 729, 731, 732, 736, 743, 664, 733, 737, 609, 739, 610, 652, 742, 734, 744, 745, 746, 691, 748, 749, 750, 695, 752, 753, 754, 755]
 ]

/-- Bounded lookup of the image index.
Source: the explicit integer reflection certificate below. -/
def reflectionOrbitTransition9 (j : Nat) : Nat :=
  (reflectionOrbitTransitionBlocks9[j / 27]!)[j % 27]!

/-- Integer identities for orbit entries 0 through 20.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_0 :
    (List.range' 0 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 21 through 41.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_1 :
    (List.range' 21 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 42 through 62.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_2 :
    (List.range' 42 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 63 through 83.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_3 :
    (List.range' 63 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 84 through 104.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_4 :
    (List.range' 84 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 105 through 125.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_5 :
    (List.range' 105 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 126 through 146.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_6 :
    (List.range' 126 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 147 through 167.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_7 :
    (List.range' 147 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 168 through 188.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_8 :
    (List.range' 168 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 189 through 209.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_9 :
    (List.range' 189 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 210 through 230.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_10 :
    (List.range' 210 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 231 through 251.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_11 :
    (List.range' 231 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 252 through 272.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_12 :
    (List.range' 252 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 273 through 293.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_13 :
    (List.range' 273 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 294 through 314.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_14 :
    (List.range' 294 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 315 through 335.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_15 :
    (List.range' 315 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 336 through 356.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_16 :
    (List.range' 336 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 357 through 377.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_17 :
    (List.range' 357 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 378 through 398.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_18 :
    (List.range' 378 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 399 through 419.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_19 :
    (List.range' 399 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 420 through 440.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_20 :
    (List.range' 420 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 441 through 461.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_21 :
    (List.range' 441 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 462 through 482.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_22 :
    (List.range' 462 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 483 through 503.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_23 :
    (List.range' 483 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 504 through 524.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_24 :
    (List.range' 504 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 525 through 545.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_25 :
    (List.range' 525 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 546 through 566.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_26 :
    (List.range' 546 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 567 through 587.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_27 :
    (List.range' 567 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 588 through 608.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_28 :
    (List.range' 588 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 609 through 629.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_29 :
    (List.range' 609 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 630 through 650.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_30 :
    (List.range' 630 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 651 through 671.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_31 :
    (List.range' 651 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 672 through 692.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_32 :
    (List.range' 672 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 693 through 713.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_33 :
    (List.range' 693 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 714 through 734.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_34 :
    (List.range' 714 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 735 through 755.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate9_35 :
    (List.range' 735 21).all (fun j ↦
      decide ((reflectionOrbitTransition9 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- The bounded image and integer reflection equation for each stored vector.
Source: G34 v1.5, Appendix A; the preceding finite integer certificates. -/
theorem reflectionOrbitCertificate9 (j : Fin 756) :
    (reflectionOrbitTransition9 j.val) < 756 ∧
    ∀ k : Fin 6, 3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 j.val))) k =
      reflectionIntegerNumerator 9 ((reflectionOrbitEntry j.val)) k := by
  have hbound : j.val / 21 < 36 := by omega
  have hc : (List.range' (j.val / 21 * 21) 21).all (fun n ↦
      decide ((reflectionOrbitTransition9 n) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition9 n))) k =
          reflectionIntegerNumerator 9 ((reflectionOrbitEntry n)) k)) = true := by
    interval_cases h : j.val / 21
    · exact reflectionOrbitCertificate9_0
    · exact reflectionOrbitCertificate9_1
    · exact reflectionOrbitCertificate9_2
    · exact reflectionOrbitCertificate9_3
    · exact reflectionOrbitCertificate9_4
    · exact reflectionOrbitCertificate9_5
    · exact reflectionOrbitCertificate9_6
    · exact reflectionOrbitCertificate9_7
    · exact reflectionOrbitCertificate9_8
    · exact reflectionOrbitCertificate9_9
    · exact reflectionOrbitCertificate9_10
    · exact reflectionOrbitCertificate9_11
    · exact reflectionOrbitCertificate9_12
    · exact reflectionOrbitCertificate9_13
    · exact reflectionOrbitCertificate9_14
    · exact reflectionOrbitCertificate9_15
    · exact reflectionOrbitCertificate9_16
    · exact reflectionOrbitCertificate9_17
    · exact reflectionOrbitCertificate9_18
    · exact reflectionOrbitCertificate9_19
    · exact reflectionOrbitCertificate9_20
    · exact reflectionOrbitCertificate9_21
    · exact reflectionOrbitCertificate9_22
    · exact reflectionOrbitCertificate9_23
    · exact reflectionOrbitCertificate9_24
    · exact reflectionOrbitCertificate9_25
    · exact reflectionOrbitCertificate9_26
    · exact reflectionOrbitCertificate9_27
    · exact reflectionOrbitCertificate9_28
    · exact reflectionOrbitCertificate9_29
    · exact reflectionOrbitCertificate9_30
    · exact reflectionOrbitCertificate9_31
    · exact reflectionOrbitCertificate9_32
    · exact reflectionOrbitCertificate9_33
    · exact reflectionOrbitCertificate9_34
    · exact reflectionOrbitCertificate9_35
  have hm : j.val ∈ List.range' (j.val / 21 * 21) 21 := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp hc j.val hm
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact h

#print axioms reflectionOrbitCertificate9
end HodgeLean.Foundations.Program.G34Native
