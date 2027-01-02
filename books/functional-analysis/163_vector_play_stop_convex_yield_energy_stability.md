# 第一百六十三章 向量 Play–Stop 算子的凸屈服集、储能与稳定性

此前各章研究基于移动区间的标量迟滞模型，证明了序保持性、阈值相加恒等式及显式 PI 逆算子的存在。在多自由度模型中，采用 Hilbert 空间的凸屈服集代替标量区间。尽管不再具有标量全序结构，法锥的单调性仍可用于建立能量恒等式和稳定性估计。本章研究一般平移凸集的向量 play–stop 算子及其在连续有限变差输入空间上的延拓。

## 163.1 从移动凸集到固定屈服集

设 $H$ 为实 Hilbert 空间，$C\subset H$ 为非空闭凸集且 $0\in C$；为保证支持函数有限，进一步假设 $C$ 有界，$\sup_{v\in C}\|v\|=M<\infty$。给定绝对连续输入 $r:[0,T]\to H$，选取初始状态 $u_0$ 使 $v_0=r(0)-u_0\in C$，考虑移动集合

$$
D(t)=r(t)-C.
$$

该路径的 Hausdorff 距离满足 $d_H(D(t),D(s))\le\|r(t)-r(s)\|\le\int_s^t\|r'(\tau)\|d\tau$。因此第157章的扫掠定理可知存在唯一绝对连续状态 $u(t)\in D(t)$，

$$
-u'(t)\in N_{D(t)}(u(t)),\quad u(0)=u_0,\qquad
\|u'(t)\|\le\|r'(t)\|\quad\text{a.e.}
$$

令 $v=r-u$，称 $u$ 为 play 状态、$v$ 为 stop 状态。法锥定义为 $N_C(v)=\{w:\langle w,z-v\rangle\le0,\ \forall z\in C\}$。由于 $D=r-C$，对于 $v=r-u$，反射平移的法锥关系为

$$
N_{D(t)}(u)=-N_C(v).
$$

事实上，对任意 $z\in C$，对应的移动集合中的点为 $r-z$，与 $u=r-v$ 之差为 $v-z$。代入法锥定义，得到上述变换恒等式。于是固定屈服集表述为

$$
\boxed{v\in C,\quad u'=r'-v'\in N_C(v)\quad\text{a.e.}}
$$

这是由输入速度驱动的固定法锥单调演化。若 $C$ 是一维对称区间 $[-a,a]$，该式退化为上述标量 stop 和 play 包含式。

## 163.2 支持函数给出的精确耗散

定义凸屈服集的支持函数

$$
\sigma_C(w)=\sup_{z\in C}\langle w,z\rangle .
$$

由于 $0\in C$ 且 $C$ 有界，$0\le\sigma_C(w)\le M\|w\|$，并且 $|\sigma_C(w)-\sigma_C(\widetilde w)|\le M\|w-\widetilde w\|$。若 $u'\in N_C(v)$，则 $\langle u',z-v\rangle\le0$ 对任意 $z\in C$ 成立。因为 $v$ 属于 $C$，上确界在 $v$ 处达到，故 $\langle v,u'\rangle=\sigma_C(u')$。

再由 $r'=u'+v'$，

$$
\langle v,r'\rangle
=\langle v,v'\rangle+\sigma_C(u')
=\frac12\frac d{dt}\|v\|^2+\sigma_C(u') .
$$

对时间积分得到功的恒等式

$$
\boxed{
\int_0^T\langle v,r'\rangle dt
=\frac12(\|v(T)\|^2-\|v(0)\|^2)+
\int_0^T\sigma_C(u'(t))dt .
}
$$

各积分均有限：$v$ 有界、$u',v'$ 可积且支持函数 Lipschitz，故各被积函数可积。最后一项为非负耗散。若闭合输入路径的 stop 状态亦恢复初值，则该周期内的净功等于非负耗散。输入返回初值未必保证 stop 状态返回，因而不能直接省略储能项。

当 $C=a\overline B_H$ 为半径 $a>0$ 的闭球时，$\sigma_C(w)=a\|w\|$，所以

$$
\int_0^T\langle v,r'\rangle
=\frac12(\|v(T)\|^2-\|v(0)\|^2)+a\,\operatorname{Var}_{[0,T]}u .
$$

这里绝对连续 Hilbert 路径的变差等于 $\int\|u'\|$。这恰与标量 play–stop 的耗散公式一致，不需要任何分量顺序结构。一般凸屈服集可能各方向的支持函数不同，因而耗散与运动方向相关，而不仅仅与路径长度相关。

## 163.3 输入速度扰动的稳定性

设两条绝对连续输入 $r,\widetilde r$ 使用相同的屈服集 $C$，对应状态 $(u,v)$ 及 $(\widetilde u,\widetilde v)$。固定法锥的单调性给

$$
\langle v-\widetilde v,u'-\widetilde u'\rangle\ge0.
$$

于是由 $v'=r'-u'$，

$$
\frac12\frac d{dt}\|v-\widetilde v\|^2
\le\langle v-\widetilde v,r'-\widetilde r'\rangle
\le\|v-\widetilde v\|\|r'-\widetilde r'\|.
$$

为避免在两状态相等时除以零，令 $d_\varepsilon(t)=\sqrt{\|v-\widetilde v\|^2+\varepsilon^2}$，$\varepsilon>0$。由链式法则 $d_\varepsilon'\le\|r'-\widetilde r'\|$ 几乎处处，对时间积分并令 $\varepsilon\downarrow0$ 得

$$
\boxed{\|v(t)-\widetilde v(t)\|\le
\|v(0)-\widetilde v(0)\|
+\int_0^t\|r'-\widetilde r'\|\,d\tau.}
$$

因此 stop 关于输入速度的 $L^1$ 扰动以及初始状态变化满足稳定性估计；play 状态差的估计还应加入输入差 $\|r(t)-\widetilde r(t)\|$，因 $u=r-v$。若输入相同，则 stop 距离非增，play 距离也等于 stop 距离，故关于初值非扩张。

上述稳定性估计依赖于两条输入导数之间的距离。下一节研究具有统一总变差控制的输入，并建立关于一致范数的另一类稳定性估计。

## 163.4 统一误差与总变差的平方根稳定性

仍由法锥单调性及 $u-\widetilde u=(r-\widetilde r)-(v-\widetilde v)$，

$$
\begin{aligned}
\frac12\frac d{dt}\|u-\widetilde u\|^2
&=\langle r-\widetilde r,u'-\widetilde u'\rangle
-\langle v-\widetilde v,u'-\widetilde u'\rangle\\
&\le\|r-\widetilde r\|_\infty(\|u'\|+\|\widetilde u'\|).
\end{aligned}
$$

应用第157章的速度控制 $\|u'\|\le\|r'\|$，$\|\widetilde u'\|\le\|\widetilde r'\|$，积分并取上确界得

$$
\boxed{\|u-\widetilde u\|_\infty^2
\le\|u_0-\widetilde u_0\|^2
+2\|r-\widetilde r\|_\infty
(\operatorname{Var}r+\operatorname{Var}\widetilde r).}
$$

该估计在具有统一总变差上界的输入类上给出关于一致范数扰动的平方根稳定性，而不需要输入导数之差较小。stop 的输出差可由 $\|v-\widetilde v\|_\infty\le\|r-\widetilde r\|_\infty+\|u-\widetilde u\|_\infty$ 估计。

与第158章标量在一致范数下的 1-Lipschitz 估计相比，此向量估计较弱，但不需要任何全序性质。该估计不主张平方根指数对任意凸集均最优，且不能在缺少总变差控制的情形下直接用于任意连续输入的延拓。

## 163.5 连续有限变差输入的延拓

设 $r:[0,T]\to H$ 连续且 $\operatorname{Var}r<\infty$，但未必绝对连续。取最大时间步长趋于零的分段线性插值 $r_n$，它们保持首末值、一致收敛于 $r$，且每个的总变差不超过 $\operatorname{Var}r$（分段线性每段的变差为端点距离之和）。固定可行初值 $u_0$，由第4节得到

$$
\|u_n-u_m\|_\infty^2
\le4\operatorname{Var}r\,\|r_n-r_m\|_\infty\longrightarrow0.
$$

因而存在一致极限 $u$，并定义 $v=r-u$。两状态均连续，且可行性 $v(t)\in C$ 由集合闭性及一致收敛保持。对任意有限划分，$u_n$ 沿该划分的增量和不超过 $\operatorname{Var}r$，取极限后再取所有有限划分的上确界，得 $\operatorname{Var}u\le\operatorname{Var}r$。同理 $v$ 变差有限（至多 $2\operatorname{Var}r$）。若取其他保持初值、一致逼近且变差一致有界的绝对连续路径，应用第4节比较两近似序列的解即得相同极限。因此这个定义与近似序列的选取无关；对绝对连续原输入，由第4节与其原扫掠解比较，证明延拓与原定义一致。

也可用变差时钟理解该延拓的速率无关性。令 $\ell(t)=\operatorname{Var}_{[0,t]}r$，连续 BV 路径的变差函数连续非减（任一有限分割的末端可由左侧时刻逼近，结合路径连续性及取分割上确界得到左连续；逆转时间同理得右连续），且在 $\ell$ 恒定的区间内 $r$ 恒定。于是可写 $r(t)=\bar r(\ell(t))$，其中 $\bar r$ 是定义在 $[0,\ell(T)]$ 的一 Lipschitz 路径（因为距离不超过对应变差）。对该路径构造绝对连续解 $\bar u$。取 $\ell_n$ 为连续非减、保持端点的分段线性插值，$r_n^*=\bar r\circ\ell_n$ 绝对连续，按第157章速率无关性其 play 为 $\bar u\circ\ell_n$。这些输入一致趋 $r$ 且变差有共同上界，故由前段唯一性

$$
u(t)=\bar u(\ell(t)),\qquad v(t)=\bar r(\ell(t))-\bar u(\ell(t)).
$$

因此连续 BV 输入对应的迟滞状态可通过变差时间重参数化构造，而无须假设物理时间存在经典导数。推广能量恒等式时，需要采用相应的 Stieltjes 或变差时间积分来定义功和耗散；本章的经典导数形式仅在绝对连续输入的情形下建立。

## 习题

<div data-mb-exercise="ch163-ex01">

证明平移反射凸集的法锥变换和固定屈服集的 stop 表述，说明绝对连续解存在唯一性的依据。

</div>

<div data-mb-exercise="ch163-ex02">

推导一般有界闭凸屈服集的支持函数耗散公式、球形屈服集的路径长度型耗散公式，并说明闭循环中何时储能项消失。

</div>

<div data-mb-exercise="ch163-ex03">

从固定法锥单调性证明 stop 状态的输入速度扰动稳定性，并说明避免在距离为零处除零的方法。

</div>

<div data-mb-exercise="ch163-ex04">

证明一致范数输入误差与总变差的平方根稳定性，并将其推广到 stop 状态。

</div>

<div data-mb-exercise="ch163-ex05">

构造连续有限变差输入的 play 延拓，证明其定义与近似序列的选取无关且满足变差界，并用变差时钟证明其速率无关性。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十三章)
