# #h-31770bdd21f5db26 测地线标量换参的来源对象

以下两个来源对象记载局部实参数的标量步骤。给定一个含初始时刻的开区间和连续函数 $g$，速率 $r$ 满足 $r'=gr$，参数满足 $s'=r$。在原书中 $g(t)=2\alpha_{\gamma(t)}(\dot\gamma(t))$。

命题 #h-4cc41a6271c04f8a（速率的显式解）：若 $\gamma(t)$ 是 $\nabla$ 的仿射参数正则测地线，则给定 $s(t_0)$ 与 $r_0>0$，使同一弧成为 $\widehat\nabla$ 测地线的正向换参解满足
$$
\frac{ds}{dt}
=r_0\exp\left(2\int_{t_0}^{t}\alpha_{\gamma(u)}(\dot\gamma(u))\,du\right).
$$

命题 #h-53f8d0ce490ee31c（初值变化的正仿射关系）：若另一组初值为 $\widetilde s(t_0)$ 与 $\widetilde r_0>0$，则积分同一换参率公式得到 $\widetilde s(t)=\widetilde s(t_0)+(\widetilde r_0/r_0)(s(t)-s(t_0))$。因此改变初始速率时缩放的是相对于初始读数的参数差；任意两种这样的仿射参数相差一个斜率为正的仿射变换。
