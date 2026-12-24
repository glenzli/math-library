# 第四十六章　完整区间随机删去小柱后，独立分支为何能带来接近维数极限的 Fourier 衰减

第 38 章的确定 Cantor 集具有算术共振，任何支撑在该集合上的概率测度都不能在全部高频上衰减到零；后面的独立分枝模型却有真正的跨位置随机性。在本章中我们专门选择一个 Euclidean 实现：每一层把保留区间等分为 $b$ 个连续子区间，每条候选边独立开放。我们将给有限层区间赋予归一密度，证明其 Fourier 增量在每一层都是条件独立的中心化和，并用有限频率网格加连续补足控制所有实频率。结果是在随机集合存活时，其 Fourier 维数几乎必然等于 Hausdorff 维数。

## 46.1 无预设空档的区间模型

固定整数 $b\ge2$、$1/b<p<1$，设 $m=bp$、$s=\log m/\log b\in(0,1)$。沿用第 42、43 章的全 $b$ 叉随机开放边模型，但本章把词数字编号为 $0,\ldots,b-1$（仅把先前编号减一）。对长度 $n$ 的词 $w=(w_1,\ldots,w_n)$，令

$$
 a_w=\sum_{j=1}^n w_j b^{n-j},\qquad
 I_w=[a_w/b^n,(a_w+1)/b^n].
$$

记 $\eta_w$ 为从根到 $w$ 所有边开放的指标，$\mathcal F_n$ 为前 $n$ 层边信息。开放区间的并 $E_n=\bigcup_{|w|=n,\eta_w=1}I_w$ 是嵌套紧集，设 $E=\bigcap_n E_n$；区间公共端点可能有两种数字展开，但不影响有限层 Lebesgue 积分。每个存活无穷词映到相应嵌套区间的唯一点，反过来任何 $x\in E$ 都有至少一条连续嵌套的开放区间链对应它（每一层取含 $x$ 的开放区间形成有限分枝树，再用无限路径论证）。因此 $E$ 非空恰对应根子树存活。

对开区间指示函数的值可在端点任意定义，令

$$
 d\mu_n(x)=p^{-n}\mathbf1_{E_n}(x)\,dx .
 \tag{46.1}
$$

若 $Z_n$ 为开放节点数，则 $\mu_n([0,1])=p^{-n}b^{-n}Z_n=W_n=Z_n/m^n$。由第 42 章，$W_n\to W$ 几乎处处并在 $L^2$ 收敛，且 $W>0$ 几乎处处在存活事件上。

**命题 46.1（密度测度的弱极限）。** 几乎处处 $\mu_n$ 弱收敛到有限正测度 $\mu$，其支撑包含于 $E$，质量为 $W$。它恰为第 43 章柱测度在 $b$ 进制数字映射下的推前。

**证明。** 对任意固定长度 $k$ 的开放词 $w$，当 $n\ge k$ 时，区间 $I_w$ 的 $\mu_n$ 质量恰为

$$
 \mu_n(I_w)=\eta_w m^{-k}W_{n-k}^{(w)},
$$

其中 $W_{n-k}^{(w)}$ 为从 $w$ 开始的子树归一化世代数，有限层公共端点零质量。由第 43 章可在一个概率一事件上令全部可数个子树极限同时成立；其右侧趋于 $\nu(C_w)=\eta_w m^{-k}W_w$，即抽象柱测度的质量。把词映为其 $b$ 进制实数，映射连续，定义 $\mu$ 为该柱测度的推前。对于任意连续测试函数 $g$，在每个长度 $k$ 的区间内取一个代表点，将 $g$ 的积分用代表值乘相应柱质量近似。有限层 $\mu_n$ 的误差至多为 $g$ 的连续模 $\omega_g(b^{-k})W_n$，推前极限的类似误差至多为 $\omega_g(b^{-k})W$。先令 $n\to\infty$，有限个柱的质量收敛，再令 $k\to\infty$；因为 $W_n$ 有界，误差趋零。由此得弱收敛。推前支撑于 $E$，质量为根柱质量 $W$。证毕。

特别，Fourier 变换采用

$$
 \widehat\mu(\xi)=\int e^{-2\pi i\xi x}\,d\mu(x),\qquad \xi\in\mathbb R .
$$

因为测试函数连续，上述弱收敛对每个固定实频率给 $\widehat\mu_n(\xi)\to\widehat\mu(\xi)$；下面得到的是更强的全频率逐样本误差控制。

## 46.2 Fourier 增量的三角多项式分解

记

$$
 \Phi(t)=\int_0^1 e^{-2\pi i t x}\,dx
 =e^{-\pi i t}\frac{\sin(\pi t)}{\pi t},\quad\Phi(0)=1,
$$

于是 $|\Phi(t)|\le\min(1,1/(\pi|t|))$（$t=0$ 取一）。令 $\epsilon_{wi}$ 表示从开放词 $w$ 通往其第 $i$ 个候选孩子的新边指标。给定 $\mathcal F_n$，这些指标独立且为 Bernoulli($p$)。父区间上原密度为 $p^{-n}$，子区间上新密度为 $p^{-(n+1)}\epsilon_{wi}$，故

$$
\begin{aligned}
 \Delta_n(\xi)&=\widehat\mu_{n+1}(\xi)-\widehat\mu_n(\xi)\\
 &=p^{-n}\sum_{|w|=n,\eta_w=1}\sum_{i=0}^{b-1}
 \left(\frac{\epsilon_{wi}}p-1\right)
 \int_{I_{wi}}e^{-2\pi i\xi x}\,dx .
\end{aligned}
\tag{46.2}
$$

对每个子区间积分换元，得精确分解

$$
\begin{gathered}
 \Delta_n(\xi)=\Phi(\xi/b^{n+1})\,G_n(\xi/b^{n+1}),\\
 G_n(t)=\frac{m^{-n}}b
 \sum_{|w|=n,\eta_w=1}\sum_{i=0}^{b-1}
 \left(\frac{\epsilon_{wi}}p-1\right)e^{-2\pi i a_{wi} t}.
\end{gathered}
\tag{46.3}
$$

因此 $G_n$ 是周期一的随机三角多项式，指数整数满足 $0\le a_{wi}<b^{n+1}$。它有 $b Z_n$ 个条件独立中心化项，系数绝对值至多 $B_0m^{-n}/b$，其中 $B_0=1/p$ 是固定常数。因父区间数量而产生的随机性被 $\mathcal F_n$ 固定；并非无条件将不同位置所有路径上的指标误作彼此独立。

## 46.3 在一个周期上作统一条件集中估计

我们先给一个简单有界变量集中界。若 $X_i$ 独立中心化且 $|X_i|\le a_i$ 为实值，那么由凸性以区间端点的割线包住 $e^{tX_i}$，再取期望，得

$$
 \mathbb E e^{tX_i}\le\cosh(ta_i)\le e^{t^2a_i^2/2}.
$$

独立性、指数 Markov 界及最优 $t$ 给
$\mathbb P(|\sum_i X_i|>u)\le2\exp(-u^2/(2\sum_i a_i^2))$。对复值中心化变量分别比较实、虚部，若复和的模大于 $u$，其中一个分量的绝对值必大于 $u/\sqrt2$；所以尾界变为

$$
 \mathbb P\left(\left|\sum_i X_i\right|>u\right)
 \le4\exp\!\left(-\frac{u^2}{4\sum_i a_i^2}\right).
 \tag{46.4}
$$

同一证明适用于给定过去后的条件独立变量。

给定一个整数 $M\ge1$，限制在过去事件 $\{W_n\le M\}$，即 $Z_n\le Mm^n$。由 (46.3)，条件均方集中参数的平方和至多

$$
 bZ_n(B_0m^{-n}/b)^2\le (B_0^2 M/b)m^{-n}.
$$

因此对每个固定 $t$、任意 $u>0$，

$$
 \mathbb P(W_n\le M,\ |G_n(t)|>u)
 \le4\exp\!\left(-\frac{b\,u^2m^n}{4B_0^2M}\right).
 \tag{46.5}
$$

若没有开放节点则多项式恒零，自动满足尾界。这里先在过去条件下应用 (46.4)，再取期望且乘过去事件的指标，所以 (46.5) 是无条件坏事件概率。

接下来在 $[0,1]$ 取等距网格 $\mathcal D_n=\{j/J_n:0\le j<J_n\}$，其中 $J_n=b^{3(n+1)}$。给定 $M$，选确定常数 $L_M>0$ 足够大，使 $bL_M^2/(4B_0^2 M)>3\log b+2$。把 $u=L_M\sqrt{n+1}m^{-n/2}$ 代入 (46.5)，对全部网格点取并集，得到

$$
 \mathbb P\!\left(W_n\le M,\
   \max_{t\in\mathcal D_n}|G_n(t)|>
   L_M\sqrt{n+1}m^{-n/2}\right)
 \le4e^{-2(n+1)}.
 \tag{46.6}
$$

概率可和，第一 Borel–Cantelli 引理不需要不同世代的独立性，于是几乎处处对足够大的 $n$ 不再发生该坏事件。取整数 $M$ 的可数交，几乎处处每个 $M$ 同时成立。

在 $\{W_n\le M\}$ 上，直接对三角多项式求导得

$$
 \|G_n'\|_\infty\le 2\pi B_0 b^{n+1}W_n
 \le 2\pi B_0 M b^{n+1}.
$$

因网格间距 $b^{-3(n+1)}$，任意实数经周期化后可距某网格点至多该间距，故从网格控制到所有 $t$ 的误差至多 $2\pi B_0 M b^{-2(n+1)}$。它小于固定倍的 $\sqrt{n+1}m^{-n/2}$，因为 $m<b$。另一方面 $W_n$ 几乎处处收敛有限，故在任一样本上可选某个整数 $M$ 大于全部 $W_n$。由 (46.6) 及有限个早期多项式有界，得到一枚有限随机常数 $C$，使

$$
 \sup_{t\in\mathbb R}|G_n(t)|
 \le C\sqrt{n+1}m^{-n/2}\qquad(n\ge0)
 \tag{46.7}
$$

几乎处处成立。这一步把任意实频率的无穷多个概率事件缩成每一世代有限个网格事件，不需要对不可数个频率逐一取概率一事件。

## 46.4 全频率衰减与 Salem 性质

由 (46.3)、(46.7) 和 $\Phi$ 的衰减，

$$
 |\Delta_n(\xi)|\le
 C\sqrt{n+1}m^{-n/2}\min\{1,b^{n+1}/|\xi|\}.
 \tag{46.8}
$$

在 $\xi=0$ 处括号取一。由于 $\widehat\mu_0(\xi)=\Phi(\xi)$，而所有增量的统一上界可和，由弱极限及望远镜和得到

$$
 \widehat\mu(\xi)=\Phi(\xi)+\sum_{n=0}^\infty\Delta_n(\xi).
$$

**定理 46.2（几乎处处 Fourier 衰减）。** 在上述完整 $b$ 进区间独立保留模型中，几乎处处有某有限随机常数 $C'$，使任意实频率满足

$$
 \boxed{|\widehat\mu(\xi)|\le
 C'(1+|\xi|)^{-s/2}\sqrt{\log(2+|\xi|)}.}
 \tag{46.9}
$$

**证明。** 只需处理 $|\xi|\ge b$。选整数 $N$ 使 $b^N\le|\xi|<b^{N+1}$。将 (46.8) 的和分成 $n<N$ 与 $n\ge N$ 两段。对前段，$\sqrt{n+1}\le\sqrt{N+1}$，并且 $b/\sqrt m>1$，所以

$$
 \sum_{n<N}|\Delta_n(\xi)|
 \le \frac{Cb\sqrt{N+1}}{|\xi|}
 \sum_{n<N}(b/\sqrt m)^n
 \le C_1\sqrt{N+1}\,m^{-N/2}.
$$

后段的和控制为
$C m^{-N/2}\sqrt{N+1}\sum_{j\ge0}\sqrt{j+1}\,m^{-j/2}$，因为
$\sqrt{N+j+1}\le\sqrt{N+1}\sqrt{j+1}$，级数有限。初始项 $|\Phi(\xi)|\le1/(\pi|\xi|)$ 也可吸收到同一上界。代入 $m=b^s$，$m^{-N/2}\le b^{s/2}|\xi|^{-s/2}$，$\sqrt{N+1}$ 由 $\sqrt{\log(2+|\xi|)}$ 的固定倍控制。小频率则由 $|\widehat\mu|\le W$ 吸收。证毕。

定义集合的 Fourier 维数为

$$
 \dim_F E=\sup\{0\le t\le1:
 \text{存在支撑在 }E\text{ 上的概率测度 }\rho,\
 |\widehat\rho(\xi)|\le C_t(1+|\xi|)^{-t/2}\}.
$$

下一章将给出常用的 Fourier–Riesz 能量恒等式；它说明该 Fourier 衰减对任何 $u<t$ 蕴含有限 Euclidean $u$-能量，故 Hausdorff 维数至少为 $u$，从而 $\dim_H E\ge\dim_F E$。另一方面，$E$ 被 $Z_n$ 个长度 $b^{-n}$ 区间覆盖，$W_n$ 有界使所有 $t>s$ 的 $t$ 次长度和趋零，故 $\dim_H E\le s$。在存活事件上，$\mu$ 总质量 $W>0$，归一为概率测度 $\mu/W$ 后由 (46.9) 可对每个 $t<s$ 吸收对数因子，故 $\dim_F E\ge s$。于是：

$$
 \dim_F E=\dim_H E=s
 \quad\text{在存活事件上几乎处处}.
 \tag{46.10}
$$

这种 Fourier 与 Hausdorff 维数相等的集合称为 Salem 集。本结论特指完整 $b$ 进子区间独立保留；若每个父区间确定地只提供某些预先固定的分离位置作为候选，(46.3) 中全区间均匀密度的条件期望关系未必成立，且可能保留第 38 章的算术共振。不能由本定理推出任意确定 Cantor 集的随机子集都有正 Fourier 维数。

## 习题

<div data-mb-exercise="ch46-ex01">

**练习 46.1。** 在 $b=3,p=2/3$ 的模型中，求 $m,s$，并说明为何有限层密度的期望总质量为一，非空时其 Hausdorff 和 Fourier 维数均是多少。

</div>

<div data-mb-exercise="ch46-ex02">

**练习 46.2。** 设 $b=2,p=3/4$，首层只有左区间保留。显式求 $G_0(t)$ 和 $\Delta_0(\xi)$，并核对 $\xi=0$ 的质量增量。

</div>

<div data-mb-exercise="ch46-ex03">

**练习 46.3。** 在 (46.5) 的条件集中界中，若 $b=2,p=3/4,M=2$，给出一个保证 (46.6) 中指数条件成立的 $L_M$ 数值。

</div>

<div data-mb-exercise="ch46-ex04">

**练习 46.4。** 证明对于任意 $m>1$，级数 $\sum_{j\ge0}\sqrt{j+1}m^{-j/2}$ 收敛，并说明它在证明 (46.9) 时如何控制高层尾项。

</div>

<div data-mb-exercise="ch46-ex05">

**练习 46.5。** 若测度满足 (46.9) 且质量为正，证明任意 $0<t<s$ 都有 $|\widehat{\mu/W}(\xi)|\le C_t(1+|\xi|)^{-t/2}$。为什么此论证本身没有给出严格端点指数 $s$ 的无对数衰减？

</div>

[查看本章题解](SOLUTIONS.md#第四十六章)
