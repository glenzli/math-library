# 第二十四章　把高斯 HMC 算到底：稳定、共振与维数步长

标准正态是一个难得的试验台：能量是圆形等高线，精确路径是一圈圈的转动，离散算法的偏差可以拿纸笔量出来。这里有两件容易误会的事。第一，接受率等于一，有时只表示算法反复在原来的半径上绕圈；第二，每个坐标的误差看起来很小，几千个坐标加在一起，仍可能把接受率压到零。我们先把单坐标变换写成明确的矩阵，然后在乘积高斯下求出能量误差的极限。

## 24.1　稳定时保的是一条稍变形的椭圆

取 $U(q)=q^2/2$、质量为一、动能 $p^2/2$。[上一章](23_hamiltonian_monte_carlo_and_reversible_proposals.md)的三步法作用在列向量 $(q,p)^{\mathsf T}$ 上。直接代入半步，可得一步矩阵
$$
Q_h=\begin{pmatrix}
1-h^2/2 & h\\
-h(1-h^2/4)&1-h^2/2
\end{pmatrix},\qquad \det Q_h=1 .
\tag{24.1}
$$

**命题 24.1（稳定性与离散能量）。** 对 $0<h<2$，令 $a=1-h^2/4$、$\theta=2\arcsin(h/2)$。任意整数 $L\ge1$ 有
$$
Q_h^L=
\begin{pmatrix}
\cos(L\theta)&\sin(L\theta)/\sqrt a\\
-\sqrt a\sin(L\theta)&\cos(L\theta)
\end{pmatrix}.
\tag{24.2}
$$
此映射保持 $\widetilde H(q,p)=(a q^2+p^2)/2$，真实能量差为
$$
\Delta H=H(q',p')-H(q,p)=\frac{h^2}{8}(q'^2-q^2),
\tag{24.3}
$$
其中记录 $(q',p')$ 时是否已经翻转动量都不改变此式。对 $h=2$，一般轨迹有线性增长；对 $h>2$，存在指数增长方向。

**证明。** $0<h<2$ 时，$\cos\theta=1-h^2/2$、$\sin\theta=h\sqrt a$，所以 $Q_h$ 在坐标 $(\sqrt a\,q,p)$ 中就是旋转矩阵。转 $L$ 次给 (24.2) 并保持变换后的半径平方。由于 $H-\widetilde H=(h^2/8)q^2$，用守恒式相减即得 (24.3)。在 $h=2$，$Q_2=-I+N$，其中 $N$ 只有右上角的 $2$ 非零且 $N^2=0$，故 $Q_2^L=(-1)^L(I-LN)$；非零动量会让位置随 $L$ 线性增大。$h>2$ 时迹为 $2-h^2<-2$ 且行列式一，两个实本征值相乘为一，必有一个绝对值大于一。

特别地，若 $L\theta\in\pi\mathbb Z$，则 $q'=\pm q$。此时每步接受概率为一，但 $|q|$ 从来不换；从固定半径出发不会接近完整正态分布。这是「平稳分布正确」远弱于「实际走得开」的一个反例。随机化路程能避开某些精确共振，但不能只看接受率就断定混合足够好。

## 24.2　一个坐标的均值与方差各是四次小量

取平稳位置和新动量作为起点，即 $q,p$ 独立 $N(0,1)$。写 $c=\cos(L\theta),\ r=\sin(L\theta)$、$\delta=h^2/8$。一维能量增量可用 (24.2)–(24.3) 写成
$$
\Delta H=\delta \begin{pmatrix}q&p\end{pmatrix}
G_h \begin{pmatrix}q\\p\end{pmatrix},\qquad
G_h=\begin{pmatrix}-r^2&cr/\sqrt a\\cr/\sqrt a&r^2/a\end{pmatrix}.
\tag{24.4}
$$

**引理 24.2（能量误差的前三阶控制）。** 在 $0<h<2$ 下有
$$
\mathbb E\Delta H=\frac{h^4r^2}{32a},\qquad
\operatorname{Var}(\Delta H)=2\delta^2\operatorname{tr}(G_h^2).
\tag{24.5}
$$
在 $h$ 足够小的区间且不限制步数 $L$ 时，中心化三阶绝对矩为 $O(h^6)$。若 $h\downarrow0$ 且 $L\theta\to\tau$，则 $h^{-4}\operatorname{Var}(\Delta H)\to \sin^2(\tau)/16$。

**证明。** 对实对称矩阵 $G$，用正交换基把它对角化，标准高斯向量仍为独立标准坐标。平方的均值为一、方差为二，所以二次型的均值为迹、方差为 $2\operatorname{tr}(G^2)$。应用到 (24.4)，迹给 $r^2(1/a-1)$，而 $1/a-1=h^2/(4a)$，得第一式。小步长时 $a$ 远离零、$c,r$ 有界，因此 $|\Delta H|$ 被常数乘 $h^2(q^2+p^2)$ 控制，中心后的三阶绝对矩也是 $O(h^6)$。当 $a\to1$ 时，$\operatorname{tr}(G_h^2)$ 中两个对角平方和为 $2r^4$，非对角的平方贡献为 $2c^2r^2$，合计趋向 $2\sin^2\tau$。再用 $2\delta^2/h^4=1/32$，得到最后的极限。

所以能量差单次实现的典型大小约为 $h^2$，而它的均值比典型量更小，阶为 $h^4$。若直接把随机误差的绝对量相加，就会算出错误的维数尺度。

## 24.3　独立坐标的误差怎样合在一起

现在目标为 $d$ 维标准正态、质量 $M=I_d$，而且从平稳位置开始，动量独立刷新。用同一 $h_d$ 和 $L_d$ 作用于各坐标。记 $D_d$ 为总能量差，$\Phi$ 为标准正态分布函数。

**定理 24.3（乘积高斯的步长和接受率极限）。** 取 $\ell>0,\tau>0,\sin\tau\ne0$，令 $h_d=\ell\,d^{-1/4}$、$L_d=\lfloor\tau/h_d\rfloor$（$d$ 充分大时至少为一步）。则
$$
D_d\Rightarrow N(v/2,v),\qquad v=\frac{\ell^4\sin^2\tau}{16},
\tag{24.6}
$$
稳态平均接受率收敛到
$$
2\Phi(-\sqrt v/2)=2\Phi\!\left(-\frac{\ell^2|\sin\tau|}{8}\right).
\tag{24.7}
$$

**证明。** 单坐标能量差独立同分布，因为初始坐标对独立，动力学也按坐标解耦。由于 $\theta=2\arcsin(h/2)\sim h$，$L_d\theta_d\to\tau$。将 (24.5) 的均值、方差各乘 $d$，得到总均值趋向 $v/2$，总方差趋向 $v>0$。三阶矩上界给 $dO(h_d^6)=O(d^{-1/2})$，所以中心化和满足 Lyapunov 中心极限定理，再加回均值即得 (24.6)。接受函数 $z\mapsto\min(1,e^{-z})$ 有界连续，因此可以对极限正态积分。若该正态的密度为 $f_{v/2,v}(z)$，则 $e^{-z}f_{v/2,v}(z)=f_{-v/2,v}(z)$，这是对指数完成平方。于是负半轴取一的概率为 $\Phi(-\sqrt v/2)$；正半轴取指数的积分在第二个正态下也是同一个值。相加得到 (24.7)。

此结果只对这个平稳乘积高斯模型及固定极限路程成立。改变目标的谱、坐标依赖或运动路程会改变误差常数与混合；例如当 $\tau$ 是 $\pi$ 的整数倍时，上式的非退化方差消失，接受率接近一并不说明探索更快。真正的代价还应把每条路径走了多少步、接受后位置移动了多少一起算。

## 习题

[查看本章题解](SOLUTIONS.md#第二十四章)

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 取 $h=1$。当 $L=3$ 和 $L=6$ 时分别求位置提案（包括最后的动量翻转不改变位置）及接受率，并说明从固定位置开始能否充分探索。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 对边界步长 $h=2$，写出 $Q_2^L(q,p)$ 的两个分量。为什么 $\det Q_2=1$ 不意味着轨迹长度有界？

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 一维高斯势能为 $\lambda q^2/2$，动能为 $p^2/(2m)$，其中 $\lambda,m>0$。缩放到标准坐标并求稳定步长的上阈值。对独立的两坐标 $\lambda_1=9,\lambda_2=1$，比较两质量皆为一与质量分别为 $9,1$ 的统一步长限制。

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** 取 $\tau=\pi/2,\ell=2$。求定理 24.3 中极限能量差的均值、方差和极限接受率。

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 仍假设 $L_dh_d\to\tau$ 且 $\sin\tau\ne0$，步长改为 $h_d=\ell d^{-\gamma}$，其中 $\gamma>0$。利用 (24.5) 比较 $\gamma>1/4$ 与 $\gamma<1/4$ 两边的平均接受率极限，无需求新的中心极限定理。

</div>

## 继续阅读

Alexandros Beskos、Natesh S. Pillai、Gareth O. Roberts、Jesús María Sanz-Serna 与 Andrew M. Stuart，[Optimal Tuning of the Hybrid Monte Carlo Algorithm](https://doi.org/10.3150/12-BEJ414)，2013；研究更广的独立同分布目标分量下的能量误差与步长。本章的常数由高斯旋转直接得到。
