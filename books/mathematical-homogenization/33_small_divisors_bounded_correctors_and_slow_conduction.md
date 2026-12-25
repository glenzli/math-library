# 第三十三章　有界正确子能给一阶误差，极慢的拍频却能拖过每一个幂

两道空间纹样各自都很快，叠起来的热阻却可能含一个很慢的拍频。对一根固定长度的棒，这个慢分量几乎没走过半个周期，贡献就像没有平均一样。上一章单靠无整数共振证明最终调和平均成立；这一章追问可以多快。我们先用一个有界原函数把积分误差变成两端的差，再构造一根正的光滑热阻棒：所有频率都不完全共振，材料的正则性很高，然而在选定尺度的整棒通量上，不存在任何正的尺度误差幂率。最后还会看到，均匀平均起点相位使热阻恰好无偏，却不使导热率无偏。

## 1　能不能用端点差控制累计误差

沿用 (32.3)，写 $\widehat b_k$ 为环面 Fourier 系数，$\beta=\widehat b_0$。正确子在这里就是把零均值热阻沿 $\omega$ 方向积分所得的有界函数。

**命题 33.1（有界正确子的一个傅里叶判据）。** 假定 $\sum_k|\widehat b_k|<\infty$ 且
$$
 \sum_{k\ne0}\frac{|\widehat b_k|}{|k\cdot\omega|}<\infty.
 \tag{33.1}
$$
则零均值连续函数
$$
 \chi(\theta)=\sum_{k\ne0}\frac{\widehat b_k}{2\pi i\,k\cdot\omega}e^{2\pi i k\cdot\theta}
$$
满足 $P_{\varepsilon,\vartheta}(x)=\varepsilon[\chi(\vartheta+\omega x/\varepsilon)-\chi(\vartheta)]$，故 $\mathcal D_\varepsilon\le2\varepsilon\|\chi\|_\infty$。特别是，若对 $k\ne0$ 有 $|k\cdot\omega|\ge\gamma |k|_\infty^{-\nu}$（$\gamma>0,\nu\ge0$），且 $b\in C^r$、整数 $r>m+\nu$，则 (32.4) 的误差为 $O(\varepsilon)$。

**证明。** 两个绝对收敛分别保证热阻的展开和 $\chi$ 的展开可一致取极限；对部分和逐模作时间积分就是端点差公式。$b$ 是实值时两相反波数成共轭，$\chi$ 也是实值。对 $C^r$ 函数，可选一个 $|k_i|=|k|_\infty$ 的坐标积分分部 $r$ 次，得到 $|\widehat b_k|\le C |k|_\infty^{-r}$。大小约 $j$ 的整波数壳至多 $C_m j^{m-1}$ 项，故两级数均收敛。代回 (32.4) 即得定量结论。$\square$

这是充分条件，不是有界正确子存在性的必要条件；不能只因某个估计不收敛就宣称实际正确子无界。更高维方程中带有可量化假设的正确子结果可参看 [Armstrong、Gloria 和 Kuusi](https://doi.org/10.1007/s00205-016-1004-0)。本章的标量一维例子只需积分，不把该方法直接外推到任意维数。

## 2　一个固定相位、光滑而没有代数速率的例子

**定理 33.2（不完全共振不保证任何正幂率）。** 存在 $m=2$ 的非共振向量 $\omega$、严格正的 $b\in C^\infty(\mathbb T^2)$ 和固定相位 $\vartheta=0$。在 $f=0,D=1$ 下写整棒表观导热率为
$$
 A_\varepsilon(\vartheta)=\frac1{\beta+P_{\varepsilon,\vartheta}(1)}.
$$
则 $A_\varepsilon(0)\to1/\beta$，但对每个 $p>0$，$|A_\varepsilon(0)-1/\beta|$ 都不是 $O(\varepsilon^p)$。

**证明。** 令 $\alpha=\sum_{j\ge1}10^{-j!}$，十进制展开有越来越长的零段而不终止，故非最终周期，因而无理。取 $\omega=(1,\alpha)$、$q_j=10^{j!}$，用相应部分和 $p_j/q_j=\sum_{i=1}^j10^{-i!}$。对 $j\ge3$，$k_j=(-p_j,q_j)$ 的小频率
$$
 \delta_j=k_j\cdot\omega=q_j\alpha-p_j,\qquad
 q_j^{-j}\le\delta_j\le2q_j^{-j}.
 \tag{33.2}
$$
下界是尾部第一项，剩下的十进制项使上界至多其两倍。$\delta_j$ 严格递减。令
$$
 b(\theta)=1+\sum_{j\ge3}a_j\cos(2\pi k_j\cdot\theta),\qquad
 a_j=q_j^{-\sqrt j}.
$$
任意固定 $r$ 阶导数的项由 $C_r a_j q_j^r$ 控制，可求和；且 $\sum a_j<1/2$，所以 $b$ 光滑而严格正，$\beta=1$。

沿固定相位零，取 $\varepsilon_j=4\delta_j$。第 $j$ 项在单位长度上的积分为 $2a_j/\pi$。所有较大的指标有更小的正 $k_i\cdot\omega$，积分里 $\sin(2\pi\delta_i/\varepsilon_j)$ 非负，因此这些项不能抵消它。较小指标的总绝对贡献至多 $\varepsilon_j\sum_{i\ge3}a_i/(2\pi\delta_{j-1})$。由 $q_{j-1}=q_j^{1/j}$，比值 $\delta_j/\delta_{j-1}\le2q_j^{-j+(j-1)/j}=o(a_j)$。于是从足够大 $j$ 起
$$
 P_{\varepsilon_j,0}(1)\ge a_j/\pi,\qquad
 \frac{a_j}{\varepsilon_j^p}\ \ge\ 8^{-p} q_j^{jp-\sqrt j}\longrightarrow\infty .
$$
在 $\beta+P\in[b_-,b_+]$ 上，$|(\beta+P)^{-1}-\beta^{-1}|=|P|/[\beta(\beta+P)]$，所以表观导热率误差也不受任何正幂率控制。非共振保证原有定性收敛，二者不矛盾。$\square$

## 3　相位平均：热阻无偏，导热率有偏

**命题 33.3（误差谱和 Jensen 正偏差）。** 若起点 $\vartheta$ 按环面均匀取，则
$$
 \mathbb E P_{\varepsilon,\vartheta}(1)=0,\quad
 \mathbb E P_{\varepsilon,\vartheta}(1)^2
 =\sum_{k\ne0}|\widehat b_k|^2
   \frac{\varepsilon^2}{\pi^2(k\cdot\omega)^2}
   \sin^2\!\left(\frac{\pi k\cdot\omega}{\varepsilon}\right).
 \tag{33.3}
$$
另一方面，
$$
 \mathbb E A_\varepsilon-\beta^{-1}
 =\mathbb E\frac{P_{\varepsilon,\vartheta}(1)^2}
                   {\beta^2[\beta+P_{\varepsilon,\vartheta}(1)]}\ge0 .
 \tag{33.4}
$$
此偏差夹在 (33.3) 的方差分别乘 $1/(\beta^2 b_+)$、$1/(\beta^2 b_-)$ 之间。对定理 33.2 的例子，连相位平均后的导热率偏差仍没有任何正幂上界。

**证明。** 均匀相位的平移保持 Haar 测度，故 $P$ 均值为零。用 Fubini，$\vartheta$ 的 $k$ 系数是 $\widehat b_k$ 乘 $\int_0^1 e^{2\pi i(k\cdot\omega)y/\varepsilon}dy$；其模平方即 (33.3) 的权重。实值性与 Parseval 给出方差。精确恒等式 $(\beta+P)^{-1}-\beta^{-1}=-P/\beta^2+P^2/[\beta^2(\beta+P)]$ 在平均后得到 (33.4)。例子在 $\varepsilon_j=4\delta_j$ 时，取 $k=\pm k_j$ 两项已经给 $\mathbb E P^2\ge4a_j^2/\pi^2$；利用 $a_j^2/\varepsilon_j^p\to\infty$，偏差也不受任何正幂控制。$\square$

即使同一种纹路随机摆放起始位置，测量很多根棒的平均导热率也不能直接等同于平均热阻的倒数。不过在满足 $O(\varepsilon)$ 累积误差的充分条件下，(33.4) 给出相位平均导热率的 $O(\varepsilon^2)$ 误差，这与单根棒只保证一阶收敛不冲突。

## 4　习题

<div data-mb-exercise="ch33-ex01">

**33.1　一条正弦足以达到一阶。** 设 $b(\theta)=\beta+a\sin(2\pi\theta_1)$，$0<a<\beta,\omega_1>0$，取 $f=0,D=1$。给出 $\chi$。找一个 $\varepsilon_j\downarrow0$ 序列，使相位 $\vartheta=0$ 的 $|A_{\varepsilon_j}(0)-1/\beta|/\varepsilon_j$ 趋于一个正数，并求这个数。

</div>

<div data-mb-exercise="ch33-ex02">

**33.2　平方根频率的简单下界。** 对 $\omega=(1,\sqrt2)$，证明存在 $\gamma>0$ 使 $|p+q\sqrt2|\ge\gamma/\max(|p|,|q|)$ 对所有非零整数向量 $(p,q)$ 成立。据此给出一个整数导数阶的充分选择来保证定理中的一阶速率。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3　频率也跟着棒长变时。** 改用 $\omega_\varepsilon=(1,1+\rho\varepsilon)$，并令 $b(\theta)=\beta+a\cos(2\pi(\theta_1-\theta_2))$，$|a|<\beta$。把棒上的热阻直接写成 $x$ 的函数。对给定 $\rho\in\mathbb R$，说明为何频率趋向共振时不应期待一致于 $\omega$ 的定性极限。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4　只含一个余弦的随机起点偏差。** 设 $b(\theta)=\beta+a\cos(2\pi k\cdot\theta)$，$k\ne0$，$\delta=k\cdot\omega\ne0$ 且 $|a|<\beta$。求 (33.3) 的精确方差，并写出 $\mathbb E A_\varepsilon-\beta^{-1}$ 的领先振荡项及一个三阶余项界。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5　只看相位平均时，解析正则也不自动给速率。** 另取整数 $\ell_1=2,\ \ell_{j+1}=10^{2\ell_j}$，令 $\alpha_*=\sum_j10^{-\ell_j}$，$q_j=10^{\ell_j}$，用前 $j$ 项构成 $p_j/q_j$。取 $a_j=e^{-q_j}$ 与 $b(\theta)=1+\sum_j a_j\cos(2\pi(-p_j,q_j)\cdot\theta)$。证明 $b$ 实解析且严格正，再用 (33.3)–(33.4) 证明相位平均导热率之偏差没有正幂上界。

</div>
