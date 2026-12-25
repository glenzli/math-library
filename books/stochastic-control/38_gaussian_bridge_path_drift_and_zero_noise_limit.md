# 第三十八章　两端都对了，中途还剩多少噪声

已经知道怎样把起点和终点配对，仍然有许多方式穿过中间时间。可以每次直走到配好的终点，也可以让路径在中途抖动再回来。若参考过程是布朗运动，熵最小的路径不是人为把所有噪声删掉，而是保留给定端点后的布朗桥。这里把剩下的噪声、逐时漂移与零噪极限一起写出来，说明什么时候「沿直线搬运」才是正确的描述。

## 38.1 固定一对端点后的路径不必重新优化

令 $Q$ 是[第三十七章](37_gaussian_endpoint_entropy_bridge_and_cross_covariance.md)的参考布朗路径律。路径空间为 $\Omega=C([0,1],\mathbb R^d)$，取一致拓扑的 Borel 集，坐标过程记为 $X$。在 $Q$ 下，$X_t=X_0+\sqrt{\varepsilon}W_t$，$X_0\sim\mathcal N(m_0,A)$ 与标准 $d$ 维布朗运动 $W$ 独立，$\varepsilon>0$。端点映射 $e\colon\Omega\to\mathbb R^{2d}$ 取 $e(\omega)=(\omega(0),\omega(1))$。记 $r=e_\#Q$ 为参考端点律，$P$ 是候选路径律，端点律为 $\pi=e_\#P$。

若 $\pi\not\ll r$，存在一个端点集合 $N$ 满足 $r(N)=0$ 而 $\pi(N)>0$。由于 $Q(e^{-1}(N))=0$、$P(e^{-1}(N))>0$，任何这样的路径律 $P$ 都有 $D(P\Vert Q)=+\infty$。若 $\pi\ll r$，令 $\rho=d\pi/dr$，用端点给参考路径增权
$$
P_\pi(d\omega)=\rho(e(\omega))\,Q(d\omega).
$$
由推前的定义，$P_\pi$ 的总质量为 $\int\rho\,dr=1$，端点律为 $\pi$。于是固定端点律以后，路径成本可以拆成两个相对熵。

**端点增权恒等式。** 对每个端点律为 $\pi\ll r$ 的 $P$，有
$$
D(P\Vert Q)=D(\pi\Vert r)+D(P\Vert P_\pi).
\tag{38.1}
$$
若 $D(\pi\Vert r)<\infty$，则 $P_\pi$ 是这类路径律中唯一达到下界 $D(\pi\Vert r)$ 的路径律。

**证明。** 若 $P\not\ll Q$，由 $P_\pi\ll Q$ 可知 $P\not\ll P_\pi$，等式两侧均为 $+\infty$。现在设 $P\ll Q$，取 $f=dP/dQ$。由于 $P(\rho(e)=0)=\pi(\rho=0)=0$，在 $P$ 有质量的部分，$\rho(e)$ 几乎处处为正。若一个路径集合对 $P_\pi$ 为零，它在 $\{\rho(e)>0\}$ 内也对 $Q$ 为零，从而对 $P$ 为零。因此 $P\ll P_\pi$，且其密度在 $\{\rho(e)>0\}$ 内可取 $f/\rho(e)$。这些密度可选择在对应参考测度下几乎处处有限。

在 $P$ 下取对数得 $\log f=\log\rho(e)+\log(f/\rho(e))$。每一项都有可积的负部分。一般地，若 $h=d\mu/d\nu$，则 $\int(\log h)_-\,d\mu=\int (h\log h)_-\,d\nu\le 1/\mathrm e$，其中 $0\log0=0$，而 $\nu$ 为概率测度。把这条估计分别用于 $f$、$\rho$、$f/\rho(e)$，第二项用端点推前换成 $\pi$ 下的积分。故三个对数可以在扩展实数意义下求和取期望，即得 (38.1)。非负性和等号由 $h\log h-h+1\ge0$ 给出，且只有 $h=1$ 时取等。因而端点熵有限时，$D(P\Vert P_\pi)=0$ 恰要求 $P=P_\pi$。

这个增权保留了参考路径的布朗桥部分。在 $Q$ 下令 $\mathcal B_t=W_t-tW_1$。它的任意有限个坐标与 $W_1$ 联合高斯、协方差为零，所以独立。连续路径的 Borel 信息由有理时刻的读数生成，因而整条桥独立于 $W_1$。又因 $X_0$ 独立于整条 $W$，桥与 $(X_0,W_1)$ 独立，因而也与端点对 $(X_0,X_1)$ 独立。对路径权重乘上 $\rho(e)$ 后，桥与端点对的联合分布仍分解为桥的原分布与新的端点律 $\pi$。由此，定理 37.2 给出的唯一最优端点律 $\pi^\star$ 具有有限端点熵，其提升 $P^\star=P_{\pi^\star}$ 是唯一最优路径律。实际抽样时，先按 $\pi^\star$ 抽端点，再独立抽一条标准 $d$ 维布朗桥 $\mathcal B$，路径为
$$
X_t=(1-t)X_0+tX_1+\sqrt{\varepsilon}\,\mathcal B_t.
$$
它的均值为 $m_t=(1-t)m_0+tm_1$。若 $C=C_\varepsilon$ 是上一章的交叉协方差，则边际协方差和跨时协方差分别为
$$
\begin{aligned}
\Sigma_t&=(1-t)^2 A+t^2 B+t(1-t)(C+C^{\mathsf T}+\varepsilon I),\\
\operatorname{Cov}(X_s,X_t)&=(1-s)(1-t)A+stB
 +(1-s)t C+s(1-t) C^{\mathsf T}
 +\varepsilon\bigl(\min(s,t)-st\bigr)I.
\end{aligned}
$$
它们由线性组合及布朗桥的协方差直接得到。两端的桥噪声恰为零，但中间不为零；中间方差也不是把两端方差直接线性平均。

## 38.2 逐时生成不需要提前看见终点

虽然抽样表示先抽到一对端点，最优路径仍可由一个只看当前状态的 Markov 过程生成。关键是最优端点律的相对密度比恰能写成独立的起点与终点因子。

**命题 38.1（终点倾斜与最优漂移）。** 存在正函数 $a,b$ 使 $dP^\star/dQ=a(X_0)b(X_1)$。令 $h_t(x)=\mathbb E_Q[b(X_1)\mid X_t=x]$，则 $a(x)h_0(x)=1$。对 $0\le t<1$，最优过程的扩散方差率仍为 $\varepsilon I_d$，漂移为
$$
b_t^\star(x)=\varepsilon\nabla_x\log h_t(x)
=\frac{\mathbb E_{P^\star}[X_1\mid X_t=x]-x}{1-t}.
$$

**证明。** 最优联合高斯的精度矩阵（即联合协方差的逆）的右上块为
$$
-A^{-1/2}K(I-K^{\mathsf T}K)^{-1}B^{-1/2}
=-I/\varepsilon,
$$
最后一步用定理 37.2 的驻点方程。参考联合高斯的对数密度含有 $-\|y-x\|^2/(2\varepsilon)$，其精度右上块也为 $-I/\varepsilon$。所以对数密度比没有混合的 $x,y$ 二次项，只剩起点项和终点项，给出所需因子。路径律保留参考条件桥，故端点比就是路径比；起点边际不变给出 $a h_0=1$。

在参考布朗转移核中乘上未来权重，时刻 $t$ 到 $t+u$ 的转移核于是乘上 $h_{t+u}(y)/h_t(x)$，只依赖当前 $x$，所以是 Markov 过程。$h$ 满足向后热方程，将该转移对平滑测试函数作短时展开，由乘积法则得到漂移 $\varepsilon\nabla\log h_t$ 和原扩散率。另一方面，对 $h_t(x)$ 的高斯积分直接对 $x$ 求导，导数的因子为 $(y-x)/(\varepsilon(1-t))$，归一后的权重正是最优过程的条件终点律。因此得到第二式。所需积分和导数有限：终点因子为指数二次式，乘上参考条件高斯后，二次精度矩阵为 $(\Gamma^{-1})_{22}+[(\varepsilon(1-t))^{-1}-\varepsilon^{-1}]I\succ0$。$\square$

由于最优过程联合高斯，给定 $X_t=x$ 的终点条件均值可由回归直接读出：
$$
\mathbb E_{P^\star}[X_1\mid X_t=x]
=m_1+\bigl[(1-t)C^{\mathsf T}+t B\bigr]\Sigma_t^{-1}(x-m_t).
$$
所以漂移对 $x$ 是仿射的，不是简单地指向一个预先选定的终点。不同位置的漂移会共同调节下一时刻的整体分布。

## 38.3 零扩散时才出现确定性的端点搬运

对于固定正定 $A,B$，令 $\varepsilon\downarrow0$。所有 $\kappa_i\to1$，故 $\|K\|_{\mathrm{op}}\to1$；极限端点律失去一个随机方向组。定理 37.2 的 $U,V$ 记号给出极限配对
$$
X_1=m_1+T(X_0-m_0),\qquad
T=B^{1/2}VU^{\mathsf T}A^{-1/2}
=A^{-1/2}(A^{1/2}BA^{1/2})^{1/2}A^{-1/2}.
$$
第二个等式将 $B^{1/2}A^{1/2}=V\operatorname{diag}(s_i)U^{\mathsf T}$ 代入。矩阵 $T$ 对称正定，满足 $TAT=B$，正是两高斯的二次代价最优输运线性部分。也可直接验证最优性：对中心化后的两端点，用
$$
2x^{\mathsf T}y\le x^{\mathsf T}Tx+y^{\mathsf T}T^{-1}y
$$
控制交叉项；右端期望由边际固定，配对 $y=Tx$ 对每一对都取得等号，所以使期望平方距离最小。

完整路径也趋于从 $X_0$ 到这个确定性 $X_1$ 的直线。为看清楚，可以在共同概率空间取同一个起点标准正态 $G$、独立标准正态 $G'$ 与布朗桥，令 $K$ 的对角系数 $\kappa$ 随 $\varepsilon$ 改变，使用
$$
X_0=m_0+A^{1/2}U G,\qquad
X_1^\varepsilon=m_1+B^{1/2}V\bigl(\operatorname{diag}(\kappa_i)G+
                            \operatorname{diag}(\sqrt{1-\kappa_i^2})G'\bigr).
$$
这给出所需的端点联合律；$\varepsilon\downarrow0$ 时 $X_1^\varepsilon$ 均方趋于 $m_1+T(X_0-m_0)$。路径差的上确界至多是这一端点差的长度加 $\sqrt{\varepsilon}\sup_t\|\mathcal B_t\|$，布朗桥的上确界有有限二阶矩（用布朗运动的最大不等式即可），故在此耦合下路径在一致范数中也均方趋于确定性插值。这里的「确定性」是给定起点后不再有随机性，起点仍按指定的高斯律抽样。

延伸阅读：Chen、Georgiou 与 Pavon 的[线性动态系统上的最优输运](https://arxiv.org/abs/1502.01265)给出超出单位布朗扩散的动态模型及零噪联系。

## 38.4 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 标量 $A=B=1$、$\varepsilon=1$。求最优路径在中点的均值和方差，并比较这时的方差与两个端点方差。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 指定末端就是参考布朗扩散的末端边际（均值 $m_0$、协方差 $A+\varepsilon I$）。代入 $C=A$ 核对 $\Sigma_t$，并由终点条件均值说明最优漂移为零。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 标量起点方差 $a>0$、终点方差 $b>0$，交叉协方差为 $c_\varepsilon$。求初始时刻 $b^\star_0(x)$ 的仿射形式；若起终均值相同但 $c_\varepsilon<a$，漂移会往什么方向作用？

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 标量零噪极限中，证明中间方差为 $\bigl((1-t)\sqrt a+t\sqrt b\bigr)^2$。与 $(1-t)a+tb$ 比较，两者何时严格不同？

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 延续练习 38.1，算 $s=1/4,t=3/4$ 时的交叉协方差。指出其中哪一项若改为只在两个随机端点之间走直线就会消失。

</div>

[查看本章题解](SOLUTIONS.md#第三十八章)
