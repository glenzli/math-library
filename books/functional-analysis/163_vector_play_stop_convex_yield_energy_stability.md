# 第一百六十三章 向量 Play–Stop 算子的凸屈服集、储能与稳定性

此前各章研究基于移动区间的标量迟滞模型，证明了序保持性、阈值相加恒等式及显式 PI 逆算子的存在。在多自由度模型中，采用 Hilbert 空间的凸屈服集代替标量区间。尽管不再具有标量全序结构，法锥的单调性仍可用于建立能量恒等式和稳定性估计。本章研究一般平移凸集的向量 play–stop 算子及其在连续有限变差输入空间上的延拓。

## 163.1 平移凸集与固定屈服集包含式

设 $H$ 为实 Hilbert 空间，$C\subset H$ 为非空闭凸集且 $0\in C$；为保证支持函数有限，进一步假设 $C$ 有界，$\sup_{v\in C}\|v\|=M<\infty$。给定绝对连续输入 $r:[0,T]\to H$，选取初始状态 $u_0$ 使 $v_0=r(0)-u_0\in C$，考虑移动集合

$$
D(t)=r(t)-C.
$$

对 $0\le s\le t\le T$，利用同一 $z\in C$ 对应的 $r(s)-z$ 与 $r(t)-z$ 给双向距离界 $d_H(D(t),D(s))\le\|r(t)-r(s)\|\le\int_s^t\|r'(\tau)\|d\tau$。各 $D(t)$ 非空闭凸，初值 $u_0\in D(0)$，且 $\|r'\|\in L^1(0,T)$。由第157章，存在唯一绝对连续轨道 $u$，满足对每个时刻的可行性 $u(t)\in D(t)$，并几乎处处满足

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

## 163.2 支持函数型耗散与能量恒等式

定义凸屈服集的支持函数

$$
\sigma_C(w)=\sup_{z\in C}\langle w,z\rangle .
$$

由 $0\in C$ 及 $M=\sup_{z\in C}\|z\|<\infty$ 得 $0\le\sigma_C(w)\le M\|w\|$。对任意 $z\in C$ 有 $\langle w,z\rangle\le\langle\widetilde w,z\rangle+M\|w-\widetilde w\|$，取上确界并交换 $w,\widetilde w$，得 $|\sigma_C(w)-\sigma_C(\widetilde w)|\le M\|w-\widetilde w\|$。当 $u'\in N_C(v)$ 时，对所有 $z\in C$ 都有 $\langle u',z\rangle\le\langle u',v\rangle$，且 $v$ 本身属于 $C$，故线性泛函在 $v$ 处达到上确界，即 $\langle v,u'\rangle=\sigma_C(u')$。此处极大点由法锥条件给出，未以无限维闭有界集的范数紧性作为前提。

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

各积分均有限，因为 $v$ 有界、$u',v'$ Bochner 可积，且 $\sigma_C$ 连续并满足线性增长界。最后一项非负。对闭合输入循环，若 stop 状态恢复初值，甚至只需其首末范数相等，储能变化即为零，净功等于非负耗散。仅有输入首末相同不足以保证储能差为零：例如 $H=\mathbb R$、$C=[-a,a]$、$a>0$、初始输入及 play 均为零，输入单调升至 $H_0>2a$ 后回到零。由158.4节，play 终值为 $a$，stop 初、终值分别为 $0,-a$，因而储能增加 $a^2/2$，不能忽略。

当 $C=a\overline B_H$ 为半径 $a>0$ 的闭球时，$\sigma_C(w)=a\|w\|$，所以

$$
\int_0^T\langle v,r'\rangle\,dt
=\frac12(\|v(T)\|^2-\|v(0)\|^2)+a\,\operatorname{Var}_{[0,T]}u .
$$

这里绝对连续 Hilbert 路径的变差等于 $\int\|u'\|$。这恰与标量 play–stop 的耗散公式一致，不需要任何分量顺序结构。在包含零的非对称凸屈服集上，支持函数甚至可能满足 $\sigma_C(w)\ne\sigma_C(-w)$；一般凸屈服集可能各方向的支持函数不同，因而耗散与运动方向相关，而不仅仅与路径长度相关。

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

## 163.4 一致范数扰动与总变差控制下的稳定性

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

由上一估计与 $C([0,T];H)$ 的完备性，$u_n$ 一致收敛于连续轨道 $u$，定义 $v=r-u$，因闭性知 $v(t)\in C$ 对所有时刻成立。任取有限划分，增量范数和的极限给 $\sum_i\|u(t_i)-u(t_{i-1})\|\le\operatorname{Var}r$，故 $\operatorname{Var}u\le\operatorname{Var}r$，且 $\operatorname{Var}v\le2\operatorname{Var}r$。如果另一绝对连续逼近序列保持输入首值且总变差一致有界，应用163.4节于两列近似，取相同初值，所得差范数趋零，故其极限唯一；当 $r$ 本身绝对连续时同理与原解一致。进一步，对两个连续 BV 输入分别采用分段线性插值，其变差不超过原变差，直接传递163.4节的估计得 $\|u-\widetilde u\|_\infty^2\le\|u_0-\widetilde u_0\|^2+2\|r-\widetilde r\|_\infty(\operatorname{Var}r+\operatorname{Var}\widetilde r)$。故平方根稳定性也保持于该延拓。

也可用变差时钟理解该延拓的速率无关性。令 $\ell(t)=\operatorname{Var}_{[0,t]}r$，连续 BV 路径的变差函数连续非减（任一有限分割的末端可由左侧时刻逼近，结合路径连续性及取分割上确界得到左连续；逆转时间同理得右连续），且在 $\ell$ 恒定的区间内 $r$ 恒定。若 $\ell(T)=0$，输入为常值，play 状态也保持初值，不需要进行时间重参数。以下设 $\ell(T)>0$。于是可写 $r(t)=\bar r(\ell(t))$，其中 $\bar r$ 是定义在 $[0,\ell(T)]$ 的一 Lipschitz 路径（因为距离不超过对应变差）。对该路径构造绝对连续解 $\bar u$。取 $\ell_n$ 为连续非减、保持端点的分段线性插值，$r_n^*=\bar r\circ\ell_n$ 绝对连续，按第157章速率无关性其 play 为 $\bar u\circ\ell_n$。这些输入一致趋 $r$ 且变差有共同上界，故由前段唯一性

$$
u(t)=\bar u(\ell(t)),\qquad v(t)=\bar r(\ell(t))-\bar u(\ell(t)).
$$

由此取得连续 BV 输入的时间重参数化不变性。准确地说，若 $\theta:[0,S]\to[0,T]$ 连续非减且保首尾端点，则对任意 $s\in[0,S]$ 有 $\operatorname{Var}_{[0,s]}(r\circ\theta)=\operatorname{Var}_{[0,\theta(s)]}r=\ell(\theta(s))$：一方面 $\theta$ 将任意有限划分映为非减划分（删除重复点），给出不超过的方向；另一方面，由连续非减且覆盖 $[0,\theta(s)]$，可为任意有限划分选取按序的原像，给出反向界。故 $r\circ\theta=\bar r\circ(\ell\circ\theta)$，其变差时间轨道仍是 $\bar r$，相应 play 由上式为 $\bar u\circ\ell\circ\theta=u\circ\theta$，stop 亦同样复合。零总变差时两输入均为常值，结论成立。本章能量恒等式的经典导数形式仍限定于绝对连续输入；连续 BV 情形应另行以 Stieltjes 或变差时间积分定义功与耗散。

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
