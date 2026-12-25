# 第二十六章　连续速度能把扩散本征模吞到哪里去

一条很长的密度波纹会被气体中的游走慢慢抹平，扩散方程把它解释成一个衰减很慢的本征模。把波纹不断挤密时，能不能还靠同一个本征模解释？用有限个速度近似，所有衰减率都是矩阵本征值；但速度若连续取值，不同速度手里的相位在每个时刻可以填满整段，原有的离散模未必还能独立存在。本章用只守恒密度的高斯速度模型把这件事算清：谱上真的有一条连续线，扩散模在一个可算的波数撞上线，超过这个波数便没有这一类本征向量。

## 26.1　每个空间频率都只剩一个秩一项

设物理松弛时间 $\tau>0$、热速度尺度 $\sigma>0$。速度测度为均值零、方差 $\sigma^2$ 的 Gaussian $\mu_\sigma$。对相对于此速度测度的分布 $f$，考虑
$$
 \partial_t f+v\partial_x f=\tau^{-1}\left(\int f\,d\mu_\sigma-f\right).
$$
此简化模型只局部守恒密度，不保留第五章完整匹配 Maxwell 模型的动量和能量。对此模型的非局部闭合及更完整的谱分析，可分别参见 [Kogelbauer 的一维模型](https://arxiv.org/abs/2003.03745)与 [Kogelbauer–Karlin 的多守恒矩分析](https://doi.org/10.1007/s00161-024-01323-2)。

取物理空间波数 $k$，改以 $\tau$ 为时间单位，以 $\sigma$ 为速度单位；速度坐标记作 $w$，其测度 $\gamma$ 为标准 Gaussian。令 $q=|k|\sigma\tau$，非零 $k$ 的符号可用 $w\mapsto-w$ 吸收。在 $H=L^2(\gamma)$ 上写
$$
  \mathcal L_q g=-(1+iqw)g+Pg,\qquad
  Pg=\langle 1,g\rangle\,1,\qquad
  \langle u,g\rangle=\int\bar u\,g\,d\gamma .
 \tag{26.1}
$$
$q>0$ 时定义域为 $\{g:wg\in H\}$；$q=0$ 时为整个 $H$。碰撞的实能量损失是 $\operatorname{Re}\langle g,\mathcal L_qg\rangle=-\|(1-P)g\|^2$，因为速度乘子虚部不贡献实部。

设 $\lambda$ 是无量纲本征值，记 $s=1+\lambda$。方程 $\mathcal L_qg=\lambda g$ 等价于
$$
 (s+iqw)g=\rho,\qquad \rho=\langle1,g\rangle.
$$
当 $\operatorname{Re}s\ne0$ 时，乘子可逆且非零本征向量必有 $\rho\ne0$，进而
$$
 1=F_{\rm res}(s,q),\qquad
 F_{\rm res}(s,q)=\int_{\mathbb R}\frac{d\gamma(w)}{s+iqw}.
 \tag{26.2}
$$
反之，若上式成立，向量 $g=(s+iqw)^{-1}$ 果然属于定义域并给出本征模。若 $\operatorname{Re}s>0$，使用指数积分及 Gaussian 特征函数可将它改写为
$$
 F(s,q)=\int_0^\infty e^{-st-q^2t^2/2}\,dt .
 \tag{26.3}
$$
这里交换积分由 $e^{-t\operatorname{Re}s}$ 支配。第八至十章的有限速度矩阵已不足以表示这个连续模型，(26.2) 的单个速度积分才是本章的色散方程。

## 26.2　慢模存在的范围是一个有限区间

**定理 26.1（唯一离散密度模与临界波数）。** 设 $q>0$，令 $q_*=\sqrt{\pi/2}$。对 $0<q<q_*$，$\mathcal L_q$ 恰有一个离开直线 $\operatorname{Re}\lambda=-1$ 的谱点；它是代数单的实本征值 $-1<\lambda(q)<0$。对 $q\ge q_*$，该直线之外没有谱点。整条直线包含在谱中，但没有本征向量。

**证明。** 首先 $\operatorname{Re}s<0$ 时，(26.2) 的每个被积项实部严格为负，不会等于一。在 $\operatorname{Re}s>0$ 写 $s=a+ib$。若 $b>0$，(26.3) 的虚部是
$$
 -\int_0^\infty h(t)\sin(bt)\,dt,\qquad
 h(t)=e^{-at-q^2t^2/2}.
$$
在连续的两个半周期合起来积分，等于第一段上的
$[h(t)-h(t+\pi/b)]\sin(bt)$ 再对 $t$ 积分。对每对半周期，这个积分严格为正，因为 $h$ 严格下降且相应第一半段的正弦为正。整个正弦积分亦严格为正。因此虚部为负；$b<0$ 时符号反过来。解 $F=1$ 只可能有实 $s>0$。在实轴正半段，$F$ 从 $F(0,q)=q_*/q$ 严格递减到零，且 $F(1,q)<\int_0^\infty e^{-t}dt=1$；这恰给定理中的分界以及 $s<1$。

令 $R_0(s)g=(s+iqw)^{-1}g$。线外在 $F_{\rm res}\ne1$ 时，可把逆写成 $R_0+R_0PR_0/(1-F_{\rm res})$，直接左右相乘核对，故没有其余谱点。在实根处 $\partial_sF<0$，所以逆有单极点，余数秩一，给出代数简单性。

在线上，写 $s=-iqw_0$。如果 $\rho\ne0$，任何本征向量都需有 $g=\rho/[iq(w-w_0)]$，不是 $L^2(\gamma)$ 函数；若 $\rho=0$，方程迫使 $g$ 支撑在 Gaussian 测度为零的单点上，也只能为零。可是，取 $g_\epsilon$ 为 $w_0$ 的 $\epsilon$ 邻域的归一化指示函数，则 $\|(s+iqw)g_\epsilon\|\le q\epsilon$，而 $\|Pg_\epsilon\|\le \gamma((w_0-\epsilon,w_0+\epsilon))^{1/2}\to0$。如果该点在预解集，就不能有这样单位范数的近似本征向量。故全线在谱中。$\square$

## 26.3　为什么最低阶仍是普通扩散

在固定 $s$ 接近一时，可以用 $e^{-st}$ 乘上 $e^{-q^2t^2/2}$ 的有限阶展开并积分。例如实 $q\to0$，
$$
 F(s,q)=s^{-1}-q^2s^{-3}+3q^4s^{-5}+O(q^6)
$$
在实 $s$ 近一的固定正区间上一致。相应的余项由高斯指数 Taylor 余项和有限的 $\int e^{-ct}t^6dt$ 控制。$F(1,0)=1,\partial_sF(1,0)=-1$，实参数下可用光滑隐函数定理（微分的局部控制仍由 $e^{-ct}$ 给出）。代入并逐次对齐系数，得
$$
  s(q)=1-q^2+q^4+O(q^6),\qquad
  \lambda_{\rm phys}(k)=-\sigma^2\tau k^2+\sigma^4\tau^3 k^4+O(k^6).
 \tag{26.4}
$$
因此扩散系数是 $\sigma^2\tau$，与早先由随机碰撞与速度相关得到的量一致。但更高阶项不是可以无条件延伸到所有波数的方程；例如截断的 $-q^2+q^4$ 在 $q>1$ 就会预言增长，这与真实模型的耗散性质相反。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　零波数不能塞进同一条竖线。** 求 $q=0$ 时从任意 $g_0$ 出发的精确演化和 $\mathcal L_0$ 的谱。写清零密度部分与全部常数速度向量分别如何变化。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　为什么不能换错半平面。** 对 $s=a+ib$、$a<0$，直接从速度积分 (26.2) 写出其实部并排除本征值。另一方面，说明当 $q>0$ 时 (26.3) 的时间积分即使在同一个 $s$ 处也有限，不能因此把两个积分认成同一个函数值。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　把高斯换成两个速度。** 将速度取作 $w=\pm1$ 且权重各半，碰撞仍用 (26.1)。求两本征值和慢支的小 $q$ 展开至 $q^4$，比较其扩散系数与高斯模型、以及慢支在何处变成复本征值。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　小波数多算一项。** 把 (26.3) 的小 $q$ 展开延伸到 $q^6$，由 $F(s(q),q)=1$ 求 $s(q)$ 的 $q^6$ 系数。解释这种有限阶计算为何不要求关于复 $q$ 存在一个解析邻域。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　给任意直线谱点造近似本征向量。** 固定 $q>0,w_0\in\mathbb R$，令 $g_\epsilon=\mathbf 1_{|w-w_0|<\epsilon}/\sqrt{\gamma(|w-w_0|<\epsilon)}$。算出 $Pg_\epsilon$ 的范数，并给出 $(\mathcal L_q+1+iqw_0)g_\epsilon$ 的误差阶。为什么这不是一个真正的本征向量？

</div>

[查看习题解答](SOLUTIONS.md#第二十六章)
