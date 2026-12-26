# 不完全 Gamma 函数的数值求值

下不完全 Gamma 积分可以写成正项级数，上不完全 Gamma 积分可以用带符号的尾部展开逼近。通过可直接计算的余项界，两种方法都给出包含真实值的区间。上尾还可用有限区间求积与指数尾界处理任意正参数。

## 正文

1. [用正项级数计算靠近原点的一段积分](01_positive_series_for_the_lower_integral.md)。推导正项级数与项间递推，用一个等比级数界控制截断误差。
2. [上端尾积分怎样给出可核对的误差](02_certified_bounds_for_the_upper_integral.md)。证明带符号的大自变量余项，以有限区间求积和指数尾界处理任意 $a>0,x>0$。

两章各五道配对习题，见[习题解答](SOLUTIONS.md)。

## 先修与出处

读者需要积分换元、分部积分、单调收敛和 Taylor 公式。正文的级数与展开使用标准的不完全 Gamma 积分记号，并从积分证明本册所用的正项与余项估计。[NIST DLMF 第 8 章](https://dlmf.nist.gov/8)

主题属于 MSC2020 的特殊函数数值逼近与求值 33F05。[MSC2020 分类表](https://msc2020.org/MSC_2020.pdf#page=83)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
