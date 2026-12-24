# 第七十四章　理想计数与解析类数公式：单位调节子如何进入 zeta 的主项

Dirichlet 单位定理给出单位对数格，Minkowski 理想类界保证理想类群有限。现在可用这两个结论计数范数不超过 $X$ 的所有非零整理想。方法是选定每个理想类的一个参考理想，将该类中的理想转化为参考理想格点模单位群的轨道；再用单位对数格的半开基本域一次且仅一次地选出自由单位方向的代表。所得到的计数区域是有界区域的同胚缩放，其体积精确地含有调节子。由计数主项，便能直接得到 Dedekind zeta 函数在 $s\to1^+$ 时的解析类数公式。

## 74.1 一个理想类对应一个理想格中的单位轨道

保持数域 $K$ 记号：次数 $N=r_1+2r_2$，$s_0=r_1+r_2$，判别式 $D_K$，类数 $h_K$，单位根数 $w_K=|\mu(K)|$，调节子 $R_K$。

固定一个理想类 $C$，选取一个非零整理想 $\mathfrak a$ 代表它的逆类。若 $\mathfrak b$ 是属于 $C$ 的非零整理想，则 $\mathfrak a\mathfrak b$ 为主理想 $(\alpha)$。由于 $\mathfrak b\subseteq A$，有 $(\alpha)=\mathfrak a\mathfrak b\subseteq\mathfrak a$，所以生成元 $\alpha\in\mathfrak a$。反过来，任意非零 $\alpha\in\mathfrak a$ 确定非零整理想
$$
 \mathfrak b=(\alpha)\mathfrak a^{-1},
$$
它属于 $C$。两个这样的 $\alpha,\alpha'$ 给出同一理想恰当 $(\alpha)=(\alpha')$，即 $\alpha'/\alpha$ 是单位。于是有双射
$$
 \boxed{
 \{\mathfrak b\subseteq A:\ [\mathfrak b]=C,\ \mathfrak b\ne0\}
 \ \longleftrightarrow\
 (\mathfrak a\setminus\{0\})/U_K .}
 \tag{74.1}
$$
其中 $U_K$ 以乘法作用于 $\mathfrak a$，因为单位乘以整理想保持它不变。范数条件则转化为
$$
 \mathcal N(\mathfrak b)\le X
 \quad\Longleftrightarrow\quad
 |\operatorname{Norm}(\alpha)|\le X\mathcal N(\mathfrak a).
 \tag{74.2}
$$

关键在于直接在 Minkowski 空间中选取这些单位轨道的代表，让有界范数条件与单位作用搭配形成真正有界的计数区域。只限制绝对范数而不限制单位方向时，区域通常无界，无法直接应用格点计数。

## 74.2 单位对数基本域与范数方向的正交化记号

在 $\mathbb R^{s_0}$ 中使用上一章的加权对数坐标。记权重向量 $\omega=(w_1,\ldots,w_{s_0})^\mathsf T$，其中实嵌入处 $w_i=1$，非实共轭代表处 $w_i=2$，所以 $\sum_i w_i=N$。记
$$
 \mathcal H=\{x:\sum_i x_i=0\},\qquad
 \Lambda=\ell(U_K).
$$
已证 $\Lambda$ 为 $\mathcal H$ 中满秩格。取其基本半开平行体
$$
 P=\left\{\sum_{j=1}^{s_0-1} t_j\lambda_j:\ 0\le t_j<1\right\},
$$
其中 $\lambda_j$ 为对数格基。每个 $\mathcal H$ 向量模 $\Lambda$ 有且只有一个在 $P$ 中的代表（把它的基坐标取小数部分）。

对任意非零 $\alpha\in K$，或者更一般地对 Minkowski 空间中每个坐标均不为零的点 $y$，定义
$$
 x_i=w_i\log|y_i|,\qquad
 t=\sum_i x_i,\qquad
 q=x-\frac{t}{N}\omega .
 \tag{74.3}
$$
于是 $q\in\mathcal H$，而对代数整数嵌入的点，$e^t=|\operatorname{Norm}\alpha|$。这里分解是沿权重向量 $\omega$ 的范数方向和平行于 $\mathcal H$ 的对数形状方向，不必将其解释成通常欧氏内积下的正交投影。

将非零代数整数 $\alpha$ 乘以任一单位，$t$ 不变，而 $q$ 加上 $\ell(u)$。于是每个单位轨道都能将 $q$ 移入 $P$，且所得对数形状唯一。两个属于同一单位轨道而都已落入 $P$ 的代表必只相差对数核中的单位根：它们的形状差是格向量，又由基本域唯一性只能为零，故该单位在 $\ell$ 下为零。这些单位根共有 $w_K$ 个，作用于非零元素时没有非平凡稳定子，因为 $\xi\alpha=\alpha$ 蕴含 $\xi=1$。所以每个轨道恰有 $w_K$ 个实际整数格点代表在所选形状基本域内。

对 $T>0$，定义 Minkowski 计数区域
$$
 S_T=\{y:\ y_i\ne0\ \forall i,\quad q(y)\in P,\quad t(y)\le\log T\}.
 \tag{74.4}
$$
由 (74.1)–(74.2)，类 $C$ 中满足范数界的非零整理想数恰为
$$
 A_C(X)=\frac1{w_K}
   \#\big(\iota(\mathfrak a)\cap S_{X\mathcal N(\mathfrak a)}\big).
 \tag{74.5}
$$

## 74.3 基本区域的体积

首先观察 $S_T=T^{1/N} S_1$：将每个物理实、复坐标同时乘 $T^{1/N}$，对应 $x_i$ 增加 $(w_i/N)\log T$，于是 $t$ 增加 $\log T$、$q$ 不变。因此缩放只改变范数上界，且体积乘 $T$。

现在精确计算体积。对于实坐标，$x_i=\log|y_i|$，将正负两边的径向体积元合并为 $2e^{x_i}dx_i$；对于复坐标，$x_i=2\log|y_i|$，极坐标面积元积分角度后为 $\pi e^{x_i}dx_i$。全部坐标相乘得
$$
 dV=2^{r_1}\pi^{r_2}e^{\sum_i x_i}\,dx_1\cdots dx_{s_0}.
 \tag{74.6}
$$
令 $q_{s_0}=-\sum_{i<s_0}q_i$，则从 $(q_1,\ldots,q_{s_0-1},t)$ 到 $x=q+t\omega/N$ 的线性变换的 Jacobian 行列式绝对值为一：其前 $s_0-1$ 列是 $e_i-e_{s_0}$，最后一列为 $\omega/N$；将前面所有行加到最后一行后，最后一行前 $s_0-1$ 个条目为零，最后一个条目为 $\sum_i w_i/N=1$，其余左上块是单位矩阵。

因此在坐标 $q_1,\ldots,q_{s_0-1}$ 上，$P$ 的投影体积恰是第七十二章定义的调节子 $R_K$（删去最后一行的对数基行列式绝对值），而 $t$ 的取值范围为 $(-\infty,\log T]$。由 (74.6)，
$$
 \begin{aligned}
 \operatorname{vol}(S_T)
 &=2^{r_1}\pi^{r_2}\int_{q\in P}dq_1\cdots dq_{s_0-1}
                    \int_{-\infty}^{\log T} e^t\,dt\\
 &=\boxed{2^{r_1}\pi^{r_2}R_K T.}
 \end{aligned}
 \tag{74.7}
$$
这里没有额外的 $\sqrt{s_0}$ 因子，因为使用的是投影坐标体积而非超平面的欧氏体积；Jacobian 计算已将这个尺度精确处理。对于 $s_0=1$ 的情形，$P$ 只含零向量，零维体积定义为一，公式仍成立。

## 74.4 有界与边界：为什么可以应用格点渐近

直接由 $q\in P$ 有界、$t\le0$ 可见，在 $S_1$ 内
$$
 x_i=q_i+(w_i/N)t\le \sup_{q\in P}q_i,
$$
各物理坐标绝对值有统一上界，故 $S_1$ 有界。若在 $S_1$ 中沿某序列有一个物理坐标趋于零，则相应的 $x_i$ 趋于负无穷；由于 $q$ 有界，必有 $t\to-\infty$，又因所有权重 $w_i>0$，于是全部物理坐标同时趋于零。因此 $S_1$ 的闭包中与坐标零集合相交的点至多为原点。

在坐标均非零的区域，半开基本域的各个面以及 $t=0$ 对应于 $x$ 的有限个仿射线性超平面。在每个实坐标固定符号、复坐标角度取局部区间的坐标图中，$\log|y_i|$ 是光滑的径向坐标变化，且其 Jacobian 非退化，所以这些超平面在物理空间中的原像是低一维光滑集合，Lebesgue 测度为零。若担心坐标图在零处奇异，可以限制在坐标绝对值至少 $1/k$ 且不超过固定上界的区域，再对所有正整数 $k$ 取可数并集；原点也为零测集。因此 $S_1$ 的边界为零测集，区域为有界 Jordan 可测集合。

我们使用如下格点计数事实：对 $\mathbb R^N$ 中满秩格 $\Lambda_0$ 及有界 Jordan 可测集合 $S$，
$$
 \#(\Lambda_0\cap tS)
  =\frac{\operatorname{vol}(S)}{\operatorname{covol}(\Lambda_0)}
                 t^N+o(t^N)\qquad(t\to\infty).
 \tag{74.8}
$$
证明很直接，将格基线性变换为标准整数格并相应变换区域；那么除以 $t^N$ 的格点数恰为网格步长 $1/t$ 的特征函数 Riemann 和。因为区域有界，边界零测，特征函数 Riemann 可积，所以这些和收敛到体积。还原线性变换的行列式因子即得 (74.8)。

对 $S_T=T^{1/N}S_1$ 应用 (74.8)，并结合参考理想格体积 (73.1)，得到
$$
 \#(\iota(\mathfrak a)\cap S_T)
  =\frac{2^{r_1}\pi^{r_2}R_K}
          {2^{-r_2}\sqrt{|D_K|}\mathcal N(\mathfrak a)}\,T+o(T).
$$
其中 $\mathfrak a$ 固定，令 $T=X\mathcal N(\mathfrak a)$，再按单位根数除以 $w_K$，代入 (74.5)，可得
$$
 \boxed{A_C(X)=
 \frac{2^{r_1}(2\pi)^{r_2}R_K}{w_K\sqrt{|D_K|}}X+o(X).}
 \tag{74.9}
$$
参考理想的范数精确消去，因此每个理想类的计数主项完全相同。这里的分式就是单个理想类的渐近密度，并非未经证明的均匀分布假设。

## 74.5 解析类数公式的右侧极限

由第七十三章类群有限，共有 $h_K$ 个理想类。对 (74.9) 求有限和，得到范数不超过 $X$ 的全部非零整理想数
$$
 A_K(X)=\frac{2^{r_1}(2\pi)^{r_2}h_KR_K}
                 {w_K\sqrt{|D_K|}}X+o(X).
 \tag{74.10}
$$

**定理（解析类数公式的实轴极限形式）。**
$$
 \boxed{\lim_{u\downarrow1}(u-1)\zeta_K(u)
   =\frac{2^{r_1}(2\pi)^{r_2}h_KR_K}
                   {w_K\sqrt{|D_K|}}.}
 \tag{74.11}
$$

**证明。** 记 (74.10) 的主项系数为 $\kappa$。对于实数 $u>1$，每个理想范数为正整数，且
$$
 \mathcal N(\mathfrak a)^{-u}
  = u\int_{\mathcal N(\mathfrak a)}^\infty x^{-u-1}\,dx.
$$
对全部理想求和，非负性允许交换求和积分，故
$$
 \zeta_K(u)=u\int_1^\infty A_K(x)x^{-u-1}\,dx.
$$
写 $A_K(x)=\kappa x+E(x)$，$E(x)=o(x)$。主项积分为 $\kappa u/(u-1)$，因此乘上 $u-1$ 后趋于 $\kappa$。余项给定任意 $\epsilon>0$，存在 $X_0$ 使 $x\ge X_0$ 时 $|E(x)|\le\epsilon x$；于是远端积分乘 $u-1$ 后绝对值至多
$$
 (u-1)u\epsilon\int_{X_0}^\infty x^{-u}\,dx
 =u\epsilon X_0^{1-u}\le u\epsilon .
$$
有限区间 $[1,X_0]$ 上 $E(x)$ 有界，积分乘 $u-1$ 后趋于零。令 $u\downarrow1$，再令 $\epsilon\downarrow0$，得到余项不贡献极限，故定理成立。证毕。

我们已经完整证明了实数 $u\to1^+$ 时的类数极限，不需要任何解析延拓假设。若以后通过独立的解析理论证明 $\zeta_K(s)$ 在 $s=1$ 邻域亚纯延拓且只有一个简单极点，则同一极限便等于其留数；但本章的计数渐近本身不自动证明复平面上的亚纯延拓。

作为核对，$K=\mathbb Q$ 时 $r_1=1,r_2=0,h_K=1,R_K=1,D_K=1,w_K=2$，右边为一，恢复 Riemann zeta 的实轴主项。对于虚二次域，$R_K=1,r_1=0,r_2=1$，所以右边为 $2\pi h_K/(w_K\sqrt{|D_K|})$。例如 $\mathbb Q(i)$ 的类数一、单位根数四、判别式负四，给出 $\pi/4$；$\mathbb Q(\sqrt{-5})$ 的类数二、单位根数二、判别式负二十，给出 $\pi/\sqrt5$。这些常数来自统一的整数格体积和单位轨道计数，而不是单独背诵的特殊 L 值。

## 习题

<div data-mb-exercise="ch74-ex01">

在数域 $K=\mathbb Q$ 的情形直接写出区域 $S_T$、其格点数，以及单位轨道数，核对 (74.5)–(74.10) 的常数。

</div>

<div data-mb-exercise="ch74-ex02">

证明在虚二次域中 $S_T$ 是除去原点的半径 $\sqrt T$ 的圆盘，其体积公式为 $\pi T$。据此解释为何计数时需要除以单位根数而不需要额外的自由单位调节子。

</div>

<div data-mb-exercise="ch74-ex03">

对 $K=\mathbb Q(\sqrt2)$，利用已知类数一、基本单位 $1+\sqrt2$，计算 (74.11) 的极限值。

</div>

<div data-mb-exercise="ch74-ex04">

设已知某数域中每个理想类的计数都满足 $A_C(X)=cX+o(X)$，其中 $c>0$ 是共同常数。证明当 $X\to\infty$，类 $C$ 中的理想在全部范数不超过 $X$ 的理想中所占比例趋于 $1/h_K$。

</div>

<div data-mb-exercise="ch74-ex05">

如果一个域的理想计数满足 $A_K(X)=\kappa X+O(X^\theta)$，其中 $0\le\theta<1$，用 (74.5) 后的积分方法证明
$$
 \zeta_K(u)=\frac{\kappa u}{u-1}+O(1)
 \qquad(u\downarrow1).
$$
说明此结论比仅知道 $o(X)$ 余项强在何处。

</div>
