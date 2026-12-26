# 统计天文学的选择效应

一份天体目录里亮星多，究竟是因为它们在空间中更多，还是因为它们能从更大的区域进入目录？本书用合成巡天推导通量限制的可见体积，计算绝对星等的 Malmquist 偏移，并用 Poisson 计数说明逆体积校正的作用及其条件。

读者需要一元积分、期望与方差、正态和 Poisson 分布。使用静态欧氏几何，固定波段，不引入消光、红移或测量误差。所有数值均来自合成模型。

## 正文

1. [通量阈值降一半，为什么不会只多看见一半天体](01_flux_limits_visible_volume_and_counts.md)。由通量几何推导可见体积和计数斜率，并用有限体积解释斜率转折。
2. [同一总体的星等均值，为什么在目录中偏亮](02_malmquist_shift_and_magnitude_distributions.md)。从体积权重求正态绝对星等的准确偏移，并比较固定距离截断与有限空间边界。
3. [怎样用有限目录估计空间数密度](03_poisson_catalogs_and_inverse_visible_volume.md)。从 Poisson 选择推导 $1/V_{\max}$ 的期望和方差，给出非齐次密度与零入选体积的反例。

[习题解答](SOLUTIONS.md)

## 延伸阅读

- 欧氏空间中的通量计数与光度分布。[Rice 大学 Star Counts 讲义](https://www.ruf.rice.edu/~baring/astr360/astr360_lec_011824.pdf#page=5)
- 不同条件化口径下的 Malmquist 偏移，见 §2–3。[Butkevich、Berdyugin 与 Teerikorpi，2005](https://academic.oup.com/mnras/article/362/1/321/1343705)
- 光度函数的逆可见体积估计，见 §I–II。[Felten，1976](https://adsabs.harvard.edu/pdf/1976ApJ...207..700F)

书稿采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 许可。
