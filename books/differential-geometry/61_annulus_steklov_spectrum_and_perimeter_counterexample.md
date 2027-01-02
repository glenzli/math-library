# 第六十一章　在圆盘上挖一个孔，为什么周长谱界会失效

圆环的边界有两个连通分支。同一角向 Fourier 模式可在内外边界具有不同振幅，其内部调和延拓将两者耦合。本章利用圆环与平圆筒的保角参数化，建立双端边界的 Steklov 特征值问题，分别分析分支常值模式与非恒定角向模式，并给出 Weinstock 不等式不能直接推广至多连通平面区域的反例。

## 61.1 拉直圆环，把两个半径留在边界上

设 $0<r<1$，$D_r=\{z\in\mathbb C:r<|z|<1\}$ 为无权 Euclidean 圆环。令 $a=\log(1/r)$。以 $x=\log(|z|/r)\in(0,a)$、$\theta=\arg z$ 作圆筒坐标，则 $|z|=r e^x$，度量变为
$$
 (r e^x)^2(dx^2+d\theta^2).
$$
由 (60.2) 的二维保角能量计算，内部能量等于平圆筒 $(0,a)\times S^1$ 的普通 Dirichlet 能量，边界线元分别为 $r\,d\theta$ 和 $d\theta$。因此可先考虑长为 $a$、圆周半径为 $1$ 且两端边界常密度为 $p,q>0$ 的平圆筒；圆环对应 $p=r,q=1$。总边界质量为 $2\pi(p+q)$。

取一个在 $L^2(S^1,d\theta)$ 归一的角向模式。对非零整数频率 $m\ge1$，以 $(u_0,u_a)$ 表示两端在该模式上的振幅。其内部系数 $h(x)$ 满足 $h''=m^2 h$，给定两端值的解为
$$
 h(x)=
 \frac{\sinh(m(a-x))}{\sinh(ma)}\,u_0
       +\frac{\sinh(mx)}{\sinh(ma)}\,u_a .
$$
取两端的外法向导数 $-h'(0),h'(a)$，则通量矩阵和边界质量矩阵分别为
$$
 T_m=m\begin{pmatrix}
          \coth(ma)&-\operatorname{csch}(ma)\\
          -\operatorname{csch}(ma)&\coth(ma)
        \end{pmatrix},\qquad
 W=\begin{pmatrix}p&0\\0&q\end{pmatrix}.
 \tag{61.1}
$$
其中 $\operatorname{csch} y=1/\sinh y$。由 Green 公式，此角向频率的能量为 $u^{\mathsf T}T_m u$，加权边界范数平方为 $u^{\mathsf T}Wu$，故特征值由广义特征值方程 $T_m u=s W u$ 决定。由于 $W$ 正定，等价地可计算实对称矩阵 $W^{-1/2}T_m W^{-1/2}$ 的普通特征值。每个正频率具有两种相互正交的实角向模式 $\cos m\theta$、$\sin m\theta$，对应同一矩阵。

零频率的系数是端点间的线性函数。相应通量矩阵为 $\frac1a\bigl(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\bigr)$；广义特征值分别是 $0$ 和
$$
 s_{\mathrm c}=\frac{1/p+1/q}{a}.
 \tag{61.2}
$$
正特征向量由 $p u_0+q u_a=0$ 确定，故边值仅在两边界分支之间变化。圆周 Fourier 模式完备，且每个频率的双端振幅空间具有完备的广义特征向量，因此得到全部边界谱。

## 61.2 最低的绕圆模式只可能来自一次频率

记 $s_m^-$ 为频率 $m$ 的较小根。$T_m$ 在同号与反号的正交方向上的两个特征值为
$$
 m\tanh(ma/2),\qquad m\coth(ma/2).
$$
这是由 $\coth z-\operatorname{csch}z=\tanh(z/2)$、$\coth z+\operatorname{csch}z=\coth(z/2)$ 直接化简得到。两者都随正实 $m$ 严格递增。第一式是两个正的递增因子的乘积；对第二式，设 $y=ma/2$，则
$$
 \frac{d}{dy}(y\coth y)=\frac{\cosh y\sinh y-y}{\sinh^2 y}>0,
$$
因为分子在 $0$ 处为零，在 $y>0$ 的导数为 $2\sinh^2 y>0$。所以对 $m_2>m_1>0$，$T_{m_2}-T_{m_1}$ 正定（它们在同一两方向对角化）。在 $u^{\mathsf T}Wu=1$ 的紧椭圆上比较二次型，得 $s_{m_2}^->s_{m_1}^-$。因此，无论内外两端密度是否相同，首个正值都由
$$
 \sigma_1=\min\{s_{\mathrm c},s_1^-\}
 \tag{61.3}
$$
即候选为分支间的反号常值模式和一次非恒定角向模式。

## 61.3 一个精确的圆环反例

取 $r=1/4$，于是 $p=1/4$、$q=1$、$a=\log4$。若旧的盘上不等式还成立，就会有 $\sigma_1\le(1+r)^{-1}=4/5$，因为总周长为 $2\pi(1+r)$。但零频率正值是 $5/\log4>4/5$，而一次频率满足
$$
 T_1-\tfrac45 W
 =\begin{pmatrix}14/15&-8/15\\-8/15&1/3\end{pmatrix}.
$$
这里用了 $\coth(\log4)=17/15$、$\operatorname{csch}(\log4)=8/15$。矩阵左上角为正，行列式为 $2/75>0$，故它正定。这意味着对所有 $u\ne0$，一次频率的 Rayleigh 商 $u^{\mathsf T}T_1 u/(u^{\mathsf T}Wu)$ 都大于 $4/5$；特别是取得的最小值也大于 $4/5$。由 (61.3)，得 $\sigma_1(D_{1/4})\,|\partial D_{1/4}|>2\pi$。

因此，上一章固定周长的 Weinstock 不等式不能直接去除单连通性假设；同心圆环已能超过圆盘对应的常数。这与第五十九章固定面积时的球形谱界并不矛盾，因为此处固定的是边界总长度，而非内部面积。圆环的平圆筒表述将边界质量分配到两个分支上，分支间由调和延拓产生的耦合影响首个正特征值。

## 习题

<div data-mb-exercise="ch61-ex01">

**练习 61.1。** 从 (61.1) 求任意 $p,q,a>0$、$m\ge1$ 的两个广义特征值的闭式，核对 $p=q$ 时退化为同号及反号两种模式。

</div>

<div data-mb-exercise="ch61-ex02">

**练习 61.2。** 对 Euclidean 圆环 $D_r$，当 $r\downarrow0$ 时证明一次频率的较小根满足 $s_1^-=1-2r^2+O(r^3)$。说明对足够小的 $r>0$，最低正值来自这个根，且 $\sigma_1(D_r)|\partial D_r|$ 仍大于 $2\pi$。

</div>

<div data-mb-exercise="ch61-ex03">

**练习 61.3。** 对 $D_r$，当 $r\uparrow1$、$a=\log(1/r)\downarrow0$ 时，求 $\sigma_1(D_r)$ 与 $\sigma_1(D_r)|\partial D_r|$ 的渐近主项，并证明所用的特征值分支确为首个正值。

</div>

<div data-mb-exercise="ch61-ex04">

**练习 61.4。** 对平圆筒取边界密度 $p=q=1$。在所有长度 $a>0$ 中找出使首个正值最大的长度（可用隐式方程表示），并证明此时首个正值乘总边界质量严格大于 $2\pi$。

</div>

<div data-mb-exercise="ch61-ex05">

**练习 61.5。** 固定平圆筒的长度 $a$，在 $p+q=2$、$p,q>0$ 的常密度中最大化 $\sigma_1$。以练习 61.4 的临界长度为分界，何时应取相等的密度，何时应取两个不同的密度？在后者给出 $pq$ 的值。

</div>

[查看本章题解](SOLUTIONS.md#第六十一章)
