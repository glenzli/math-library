# 第四十二章　让一个均匀初温逐渐消散，热含量怎样记录扭转刚度与最低频率

一个固定边界的有界区域，既可以用频率刻画，也可以用一个简单的实验刻画：内部一开始处处具有单位温度，边界维持零温度，观察总热量随时间减少的过程。频率计数对每个正交振型一视同仁，热含量却只记初始常函数与各振型的相互投影。因此热含量不是热迹。它给出的是一份有权谱测度，积分一次恰好恢复扭转刚度，而反复积分得到一族可比较的形状泛函。这一章将从 Dirichlet 谱展开严格证明这些关系，并说明怎样仅由正权逆矩恢复最低可见频率。

## 42.1 从谱基到热含量

设 $\Omega\subset\mathbb R^d$ 为非空有界开集，并令 $A=-\Delta_D$ 为 $H_0^1(\Omega)$ 上 Dirichlet 能量所定义的正自伴算子。由 Poincaré 不等式和 Rellich 紧嵌入，$A^{-1}$ 为紧正自伴算子。在本章使用紧自伴谱定理：存在一组实 $L^2(\Omega)$ 标准正交基 $\phi_j$，使

$$
 A\phi_j=\lambda_j\phi_j,\qquad
 0<\lambda_1\le\lambda_2\le\cdots,\qquad \lambda_j\to\infty.
$$

重特征值按重数排列。令 $V=\operatorname{vol}_d(\Omega)>0$，$b_j=\int_\Omega\phi_j$，$a_j=b_j^2$。常函数 $1$ 属于 $L^2$，但并不属于 $H_0^1$；因此初始条件在 $L^2$ 意义下给定，不要求初始边界相容性。定义

$$
 u(t)=e^{-tA}1=\sum_j b_j e^{-t\lambda_j}\phi_j,\qquad
 Q_\Omega(t)=\langle 1,u(t)\rangle,\quad t\ge0.
$$

这里 $Q_\Omega$ 称为 Dirichlet 热含量，内积是实 $L^2$ 内积。

**命题 42.1（热含量与正谱测度）。** 有

$$
 \sum_j a_j=V,\qquad
 Q_\Omega(t)=\sum_j a_j e^{-t\lambda_j}
 =\int_{[\lambda_1,\infty)}e^{-t\lambda}\,d\mu(\lambda),
 \qquad \mu=\sum_j a_j\delta_{\lambda_j}.
 \tag{42.1}
$$

重特征值上的总权等于常函数在对应特征子空间正交投影的范数平方，而与子空间内选用的标准正交基无关。

**证明。** 对 $1$ 应用 Parseval 等式得到首个公式。算子 $e^{-tA}$ 在每个特征向量上乘以 $e^{-t\lambda_j}$，故内积展开得到第二个公式，级数绝对收敛，因为 $a_j\ge0$ 且 $\sum_j a_j=V$。特征子空间上的投影范数平方由正交投影唯一决定，因此总权不随基改变。证毕。

这与热迹 $\operatorname{Tr}e^{-tA}=\sum_j e^{-t\lambda_j}$ 的每项单位权不同。举例来说，若 $\Omega=(0,L)$，偶数编号的正弦振型积分为零；它们贡献热迹却不贡献热含量。

## 42.2 时间导数、可见频率与严格不等式

对任意 $t_0>0$ 和非负整数 $k$，函数 $\lambda^k e^{-t_0\lambda}$ 在 $\lambda\ge\lambda_1$ 上有界。因此 (42.1) 在 $t\ge t_0$ 上可逐项任意次求导：

$$
 (-1)^k Q_\Omega^{(k)}(t)=\sum_j a_j\lambda_j^k e^{-t\lambda_j}>0,\qquad t>0.
 \tag{42.2}
$$

正测度 $\mu$ 的支持由具有正总权的特征值组成。记最小支持点为 $\lambda_*$，记该点权为 $a_*>0$。

**命题 42.2（热含量的衰减与对数凸性）。** 对 $t>0$，

$$
 a_*e^{-t\lambda_*}\le Q_\Omega(t)\le Ve^{-t\lambda_*},
 \qquad
 \lim_{t\to\infty}e^{t\lambda_*}Q_\Omega(t)=a_*,
 \tag{42.3}
$$

$$
 (\log Q_\Omega)''(t)
 =\frac{\sum_j a_j\lambda_j^2 e^{-t\lambda_j}}{Q_\Omega(t)}
 -\left(\frac{\sum_j a_j\lambda_j e^{-t\lambda_j}}{Q_\Omega(t)}\right)^2\ge0.
 \tag{42.4}
$$

**证明。** 最小支持点贡献第一个下界；所有有权点均大于等于它，故有上界。乘以 $e^{t\lambda_*}$ 后用支配收敛，非最小点的项趋零，得到极限。式 (42.4) 由 (42.2) 直接求导，且右边是概率分布 $\nu_t(\{\lambda\})=e^{-t\lambda}\mu(\{\lambda\})/Q_\Omega(t)$ 下 $\lambda$ 的方差。证毕。

特别地，$-\frac{d}{dt}\log Q_\Omega$ 是随时间非增的频率加权平均，并最终趋于 $\lambda_*$。后一结论可对 $(\lambda-\lambda_*)e^{-(\lambda-\lambda_*)t}$ 使用支配收敛来证明。若 $\Omega$ 连通，Dirichlet 第一特征函数由 Rayleigh 极小和强最大值原理可取为正，故其积分正，$\lambda_*=\lambda_1$。这一步需要常函数实际看得见第一特征空间；对一般初始向量不能省略它。

这里的对数凸性事实上严格。若 $\mu$ 集中在一个特征值，则由谱展开可知 $1$ 属于该特征空间，特别地 $1\in H_0^1(\Omega)$。常函数的弱梯度为零，Poincaré 不等式迫使其 $L^2$ 范数为零，与 $V>0$ 矛盾。因此 $\nu_t$ 至少有两个支持点，方差严格正。也由此得到 $Q_\Omega(t)<Ve^{-t\lambda_*}$ 对每个 $t>0$ 成立。

## 42.3 热含量的逆谱矩

对 $p\ge0$ 定义

$$
 M_p(\Omega)=\int\lambda^{-p}\,d\mu(\lambda)=\sum_j a_j\lambda_j^{-p}.
 \tag{42.5}
$$

其中 $M_0=V$。对实数 $p>0$，Gamma 积分和 Tonelli 定理给

$$
 M_p=\frac1{\Gamma(p)}\int_0^\infty t^{p-1}Q_\Omega(t)\,dt.
 \tag{42.6}
$$

令 $v=A^{-1}1$，它是 $-\Delta v=1$ 的 Dirichlet 弱解。按第八章的归一约定，扭转刚度 $T=\int_\Omega v$。于是

$$
 M_1=\langle1,A^{-1}1\rangle=T,\qquad M_2=\|v\|_{L^2}^2.
 \tag{42.7}
$$

对整数 $k\ge1$，若 $v_0=1$ 且 $v_k=A^{-1}v_{k-1}$，则 $M_k=\int_\Omega v_k$。这样的逆矩既可从热方程，也可从有限次椭圆求解来计算。

**定理 42.3（逆矩的对数凸性与谱端恢复）。** 对 $p\ge0,\ h>0$，

$$
 M_{p+h}^2<M_pM_{p+2h}.
 \tag{42.8}
$$

定义 $r_p=M_{p+1}/M_p$。它随实数 $p\ge0$ 严格递增，且

$$
 r_p<\lambda_*^{-1},\qquad
 \lim_{p\to\infty}r_p=\lambda_*^{-1},\qquad
 \frac{T}{V}\le r_p.
 \tag{42.9}
$$

**证明。** 取 $L^2(\mu)$ 中 $\lambda^{-p/2}$ 和 $\lambda^{-p/2-h}$，Cauchy–Schwarz 得到 (42.8) 的非严格式；相等要求 $\lambda^{-h}$ 在 $\mu$ 支持上常值，上一节已排除此情形。对 $\delta>0$，以 $d\eta_p=\lambda^{-p}d\mu/M_p$ 归一化，得到

$$
 r_{p+\delta}-r_p=
 \frac{\operatorname{Cov}_{\eta_p}(\lambda^{-1},\lambda^{-\delta})}
 {\int\lambda^{-\delta}\,d\eta_p}.
$$

对独立同分布的 $\lambda,\sigma$，协方差等于

$$
 \tfrac12\mathbb E[(\lambda^{-1}-\sigma^{-1})(\lambda^{-\delta}-\sigma^{-\delta})].
$$

两函数都严格递减，且分布不集中于一点，故协方差严格正。$r_p$ 是 $\lambda^{-1}$ 的严格加权平均，严格小于 $\lambda_*^{-1}$。再用 $\lambda_*^pM_p=\int(\lambda_*/\lambda)^p\,d\mu\to a_*$，便得其比值极限。$r_0=T/V$，由单调性得到最后一个式子。证毕。

因此，在连通域上，从热含量积分所得的有限矩有一串递减的特征值上界 $M_p/M_{p+1}\downarrow\lambda_1$，其中第一项就是 $V/T$。这没有把扭转刚度直接等同于第一特征值：严格不等式 $\lambda_1T<V$ 正体现了常函数包含多个振型。

## 42.4 缩放与分解

若 $c>0$，将区域缩放为 $c\Omega$。标准正交振型变为 $\phi_{j,c}(x)=c^{-d/2}\phi_j(x/c)$，特征值变为 $c^{-2}\lambda_j$，积分权变为 $c^d a_j$。

**推论 42.4（尺度规律）。** 对 $p\ge0$，

$$
 Q_{c\Omega}(t)=c^dQ_\Omega(t/c^2),\qquad
 M_p(c\Omega)=c^{d+2p}M_p(\Omega),\qquad
 r_p(c\Omega)=c^2 r_p(\Omega).
 \tag{42.10}
$$

**证明。** 将缩放后的特征值和权代入 (42.1)、(42.5) 即得。证毕。

所以 $M_p/V^{1+2p/d}$ 对整体缩放不变；比较大小不同的区域时，这个归一量比裸矩更合适。若区域是有限个两两不交开集的并，Dirichlet 能量和 $L^2$ 都为直和，故热含量及各矩分别相加。比如两个不同长度区间的总热含量，长时间指数由较长区间决定，而非简单地把两区间平均。下一章通过正交乘积区域展示一种完全不同的精确关系。

## 习题

<div data-mb-exercise="ch42-ex01">

证明 $Q(t+s)V\ge Q(t)Q(s)$ 对 $t,s\ge0$ 成立，并确定何时严格。

</div>

<div data-mb-exercise="ch42-ex02">

在连通有界域上，证明 $M_p>0$，并给出 $M_2$ 与 $V,T,\lambda_1$ 的严格双边界。

</div>

<div data-mb-exercise="ch42-ex03">

设有权测度只有两个点，$\mu=3\delta_2+\delta_8$。求 $M_0,M_1,M_2,r_0,r_1$，并计算 $r_p$ 的极限。

</div>

<div data-mb-exercise="ch42-ex04">

证明对任意 $p>0$，$M_p/V^{1+2p/d}$ 和 $r_p/V^{2/d}$ 对相似缩放不变。若尺度加倍而维数为三，$M_2$ 与 $r_2$ 分别变为原来的多少倍？

</div>

<div data-mb-exercise="ch42-ex05">

令 $\Omega$ 为两个互不交的区间，长度为 $1,2$。只利用正弦基确定热含量最小支持点及其权，并求 $\lim_{t\to\infty}e^{\pi^2t/4}Q_\Omega(t)$。

</div>

[查看本章题解](SOLUTIONS.md#第四十二章)
