# 色彩表征的数学

本书从具体例子进入色彩表征的数学，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [同一种颜色可以来自不同光谱吗](01_introduction_to_mathematics_of_colour.md)
2. [一次重新定标如何改变三通道色度](02_chromatic_adaptation_geometry.md)
3. [三盏原色为什么不能配出所有颜色](03_gamut_convex_mixtures.md)
4. [为什么黑白各一半不是代码正中间](04_srgb_encoding_and_linear_light.md)
5. [相对于哪一个白：CIELAB 与色差](05_cielab_reference_white_and_colour_distance.md)
6. [换灯的三个读数，何时真能由旧读数算出](06_relighting_factorization_and_metamer_error.md)
7. [只有三个旧读数，新颜色还能落在哪些位置](07_reflectance_fibres_and_sharp_channel_bounds.md)
8. [超出屏幕能显示的范围，最近的颜色怎么找](08_gamut_projection_and_neutral_rays.md)
9. [一点代码的舍入，会变成多大的色差](09_local_lab_metric_and_quantisation.md)

10. [纸面之下的光：双通量如何形成反射率](10_diffuse_two_flux_layer_and_substrate.md)
11. [用反射和透射分开估计吸收与散射](11_two_flux_parameter_identification_and_conditioning.md)
12. [两层纸交换上下，哪一种排法更亮](12_two_flux_layer_order_and_pairwise_swap.md)
13. [周期叠层要多厚，才能忘掉最下面的底色](13_periodic_diffuse_stacks_and_backing_memory.md)
14. [两种油墨各印多少，不等于知道它们怎样重叠](14_halftone_spectral_area_and_overprint_overlap.md)
15. [为什么先取幂再平均，可能更接近实际印样](15_yule_nielsen_power_means_and_identifiability.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

前三章把光谱、色度与原色的可配范围分开。第四章辨认线性光与数字编码；第五章在固定参考白下构造 CIELAB，说明它的可逆范围及色差度量。第六章用最小列依赖分类可精确换灯的照明倍数，并给出球模型的最坏误差；第七章在有界反射率集合上求给定读数的新通道范围。第八章比较线性显示色域的最近投影与保方向映射；第九章在固定白下推导编码舍入对 Lab 色差的最坏与均方影响。

第十章用两股通量计算纸层等散射材料怎样反射和透射，第十一章给出两种有效光学厚度的唯一反演、可行域和变暗时的误差界限。
