# 第三十六章　光束越收越窄时，最小的束腰为什么不一定在焦距处

同一片薄透镜，照它的若是很宽的准直光束，最小光斑往往在标称焦距附近；照它的若是一束已经不太宽、方向分布又较散的光，继续拿同一个焦距当作最小光斑位置，就会量到偏差。我们不先假设光束一定是高斯形，而是只问三个可测量的二阶量：位置的宽度、角度的宽度，以及处在边缘的光是否有朝内的趋势。上一章的相空间剪切使三者的演化变成矩阵乘法；波动的不确定性界保证再理想的无损光学元件也无法把整束光压成一个零宽度的点。

## 36.1　三个矩足以计算无损二次系统里的束宽

令 $\|u\|_2=1$（非零光束按总功率归一），记 $\langle h\rangle_W=\iint h(x,p)W_u(x,p)\,dx\,dp$。均值向量为 $\mu=(\bar x,\bar p)^T=(\langle x\rangle_W,\langle p\rangle_W)^T$。按第 35 章的两个边缘，位置和方向方差就是相应光强分布的方差。用
$$
 \Sigma=
 \begin{pmatrix}
 \sigma_x^2&\sigma_{xp}\\ \sigma_{xp}&\sigma_p^2
 \end{pmatrix}
 =\left\langle (Z-\mu)(Z-\mu)^T\right\rangle_W,
 \quad Z=(x,p)^T
 \tag{36.1}
$$
记录宽度和朝内、朝外的关系。$\sigma_{xp}<0$ 表示相对于束心的横向位移和传播角度负相关；这不要求相空间图逐点为正。

**命题 36.1（二阶矩的仿射搬运）。** 在第 35 章的二次系统中，若光线坐标变换为 $Z\mapsto S Z+d$，则
$$
 \mu\mapsto S\mu+d,\qquad
 \Sigma\mapsto S\Sigma S^T,\qquad
 \det\Sigma\mapsto\det\Sigma.
 \tag{36.2}
$$
薄透镜和自由段的任意无削光组合也满足这些式子。

**证明。** 从 (35.5) 或 (35.7) 得 $W_{\mathrm{out}}(Z)=W_{\mathrm{in}}(S^{-1}(Z-d))$，且 $\det S=1$。在矩积分里换变量，先算均值，再把均值从 $SZ+d$ 中减掉，就得 (36.2) 前两式。取行列式给第三式。推导只用积分线性及变量代换，不借用概率分布的正性。$\square$

常把 $\mathcal E=\sqrt{\det\Sigma}$ 称为这一个横向平面上的 RMS 相空间发射度。它不是在某个有正负抵消的图上取凸包面积，而是三个二阶矩形成的量。它在无损线性光学系统中守恒；硬孔径选择性滤掉光线，不属于 (36.2) 的可逆输运。

## 36.2　为什么发射度有衍射下界

**定理 36.2（二阶矩衍射极限）。** 若归一化振幅有足够的衰减和正则性，则
$$
 \sigma_x^2\sigma_p^2-\sigma_{xp}^2\ge\varepsilon^2/4.
 \tag{36.3}
$$
等号成立当且仅当振幅为一个可平移、加倾角与二次相位的高斯，即
$$
 u(x)=C\exp\left[-\frac{(x-\bar x)^2}{4\sigma_x^2}
     +\frac{i}{\varepsilon}\left(\bar p(x-\bar x)+\frac{\alpha}{2}(x-\bar x)^2\right)\right]
 \tag{36.4}
$$
（$C$ 是归一化的非零常数，$\alpha\in\mathbb R$）。

**证明。** 在复 Hilbert 空间用第一变量共轭的内积。令
$F=(x-\bar x)u$、$G=(-i\varepsilon\partial_x-\bar p)u$。由第 35 章的边缘和 Fourier 等距，$\|F\|_2^2=\sigma_x^2,\ \|G\|_2^2=\sigma_p^2$。再由 (35.4)，
$\operatorname{Re}\langle F,G\rangle=\int (x-\bar x)[\int pW\,dp-\bar p|u|^2]\,dx=\sigma_{xp}$。虚部来自
$$
 \operatorname{Im}\langle F,G\rangle
 =-\frac{\varepsilon}{2}\int(x-\bar x)(|u|^2)'\,dx
 =\frac{\varepsilon}{2}.
$$
于是 Cauchy–Schwarz 给 (36.3)，也说明 $\Sigma$ 严格正定。等号必须有 $G=\gamma F$；由内积虚部得 $\operatorname{Im}\gamma=\varepsilon/(2\sigma_x^2)>0$。解一阶方程
$u'=i[\bar p+\gamma(x-\bar x)]u/\varepsilon$，恰得 (36.4)，其中 $\alpha=\operatorname{Re}\gamma$。反之这样的振幅确有上述线性相关，因此取等。$\square$

等号并不要求 $\sigma_{xp}=0$；带有会聚二次相位的高斯仍可达到发射度下界。将一束光的强度拟合得很像高斯也不够，必须检查对应的相位结构。否则角谱可能更宽，发射度也会大于最小值。

## 36.3　透镜焦距和最小 RMS 束宽不是同一个定义

设 $z=0$ 是自由段的起点。由 $S=\begin{pmatrix}1&z\\0&1\end{pmatrix}$，
$$
 \sigma_x^2(z)=\sigma_x^2+2z\sigma_{xp}+z^2\sigma_p^2 .
 \tag{36.5}
$$
若允许沿直线的正、负 $z$ 比较，则束腰在 $z_*=-\sigma_{xp}/\sigma_p^2$，在那里
$$
 \sigma_{x,\min}^2=\frac{\det\Sigma}{\sigma_p^2}
                  \ge\frac{\varepsilon^2}{4\,\sigma_p^2}.
 \tag{36.6}
$$
只允许 $z\ge0$ 时，若 $z_*<0$，可见范围内的最小值就是入射截面；不能用上游虚束腰冒充下游焦点。

例如入射薄透镜前 $\sigma_{xp}=0$、$\sigma_x^2=A$、$\sigma_p^2=C$，焦距 $f>0$。利用 $p\mapsto p-x/f$，透镜后变成
$$
 \sigma_{x,+}^2=A,\quad \sigma_{xp,+}=-A/f,\quad
 \sigma_{p,+}^2=C+A/f^2 .
$$
所以透镜后的真实二阶矩束腰及方差为
$$
 z_*=\frac{f}{1+f^2 C/A}<f,\qquad
 \sigma_{x,\min}^2=\frac{AC}{C+A/f^2}.
 \tag{36.7}
$$
按几何光线相交的位置 $z=f$ 读数，则由 (36.5) 得 $\sigma_x^2(f)=f^2 C$，严格更大。$C>0$ 不是经验附加项，而是 (36.3) 在有限束宽下强制要求；当 $f^2 C/A\ll1$，束腰才接近标称焦距。这里没有有限孔径、像差或透镜厚度。若入射光在透镜前本就会聚，或能量有长尾且二阶矩不存在，不能直接套用 (36.7)。

## 36.4　不同束心不相干地叠加，也会改变发射度

对有限组互不相干的束 $u_j$，若各自功率归一，混合权重 $w_j\ge0,\ \sum_j w_j=1$，令 $W=\sum_jw_j W_{u_j}$。设各束的均值、协方差为 $\mu_j,\Sigma_j$，则混合后的协方差恰为
$$
 \Sigma=\sum_j w_j\Sigma_j+\sum_j w_j(\mu_j-\mu)(\mu_j-\mu)^T,
 \qquad \mu=\sum_j w_j\mu_j .
 \tag{36.8}
$$
第一项来自各束自身，第二项来自束心的散布。展开 (36.1) 并利用每束关于自身均值的一阶矩为零即可证明。若每束通过同一无损二次系统，(36.2) 对混合也成立，因为输运和矩积分在 $W$ 上都是线性的。相反，相干地叠加振幅会产生交叉项，不能用 (36.8) 忽略干涉。

## 习题

<div data-mb-exercise="ch36-ex01">

**36.1　一个负的相空间图怎么给出正方差。** 对实数 $a,b$，把 $\langle[a(x-\bar x)+b(p-\bar p)]^2\rangle_W$ 写成一个 $L^2$ 范数。再解释为什么这里的正性只约束二阶矩，不排除 $W$ 在某些点为负。

</div>

<div data-mb-exercise="ch36-ex02">

**36.2　有二次相位的高斯是不是仍在极限上。** 对 (36.4) 取 $\bar x=\bar p=0$，指定 $\sigma_x^2=A>0,\alpha\in\mathbb R$。不积分 $W$，直接算 $\sigma_{xp},\sigma_p^2$ 并核对 (36.3) 取等。$\alpha<0$ 时自由段的束腰在入口之前还是之后？

</div>

<div data-mb-exercise="ch36-ex03">

**36.3　一块具体透镜前后的最小光斑。** 用无量纲单位，入射 $\sigma_x^2=4,\sigma_p^2=1,\sigma_{xp}=0$，取 $\varepsilon=2$、$f=2$。求实际束腰距透镜的位置、最小位置方差、标称焦面的位置方差。判断这一束是否达到发射度极限。

</div>

<div data-mb-exercise="ch36-ex04">

**36.4　二次梯度介质里，束宽何时完全不变。** 针对 $V(x)=\omega^2x^2/2,\omega>0$，写出 (36.2) 的 $S_z$，由此求 $\sigma_x^2(z)$。给出它对所有 $z$ 恒定的充要条件；说明这个检验是否就证明 $W$ 本身不变。

</div>

<div data-mb-exercise="ch36-ex05">

**36.5　两束各自理想，合起来还能理想吗。** 将两束各自饱和 (36.3) 的同形未加二次相位高斯光作等权不相干混合，横向束心分别为 $-d,+d$，方向均值都为零。若各束位置方差为 $A$，求混合的 $\det\Sigma$，并判定何时还能达到原衍射下界。

</div>

[查看习题解答](SOLUTIONS.md#第三十六章)
