# 第十五章　Doob 驱动过程与路径倾斜

在一段轨迹上给跃迁次数或停留时间加权，会改变整条路径的抽样方式。问题是，这个抽样能否由一组新的、与时间无关的跃迁率实现？答案在有限图上很具体：倾斜矩阵的主右特征向量重排各条边的速率，主特征值扣除总权重的指数增长。新过程并不等于有限时间的规范倾斜，二者恰好相差端点因子。本章先算出这个差别，再用路径相对熵解释为什么由特征向量得到的速率也是一个变分问题的唯一最优解。

## 一、倾斜半群从哪里来

设状态集 \(E\) 有限，连续时间链不可约，跃迁率为 \(k_{ij}\geq 0\)（\(i\ne j\)）。记离开率为 \(\lambda_i=\sum_{j\ne i}k_{ij}\)，生成矩阵作用在列函数上：
\[
 (Qu)(i)=\sum_{j\ne i} k_{ij}\bigl(u(j)-u(i)\bigr).
\]
固定边权 \(d_{ij}\in\mathbb R\) 和状态权 \(f_i\in\mathbb R\)，定义可加量
\[
 A_T=\sum_{0<t\le T:\,X_t\ne X_{t-}}d_{X_{t-},X_t}
       +\int_0^T f_{X_t}\,dt.
\]
第八章对熵流的倾斜是其中一个例子；当前并不要求 \(d_{ij}\) 反对称。对实数 \(\theta\) 设
\[
 (L_\theta u)(i)=\sum_{j\ne i} k_{ij}e^{\theta d_{ij}}u(j)
                           +(-\lambda_i+\theta f_i)u(i).
\]
对任意列函数 \(u\)，有
\[
 \mathbb E_i\bigl[e^{\theta A_T}u(X_T)\bigr]=(e^{T L_\theta}u)(i).
\]

**推导。** 固定上界 \(\Lambda\ge\max_i\lambda_i\)。用速率 \(\Lambda\) 的泊松时钟，在每次敲钟时从 \(i\) 以概率 \(k_{ij}/\Lambda\) 跳到 \(j\ne i\)，其余概率留在原地。因而时段 \(h\) 中的跃迁数不超过均值 \(\Lambda h\) 的泊松变量，即使乘上每跃迁一个固定指数权，至少两次敲钟的贡献仍为 \(O(h^2)\)。无跃迁时的权重给出 \(1+h(-\lambda_i+\theta f_i)+O(h^2)\)，恰一次 \(i\to j\) 的贡献为 \(h k_{ij}e^{\theta d_{ij}}+O(h^2)\)。加权算子因此是 \(I+hL_\theta+O(h^2)\)。由 \(A_T\) 的可加性和马尔可夫性，这些算子组成半群，解有限维常系数微分方程即得上式。

取足够大的常数 \(c\)，则 \(L_\theta+cI\) 是不可约非负矩阵且对角元严格为正。Perron–Frobenius 定理给出主特征值 \(\psi(\theta)\) 和分别严格为正的左右特征向量 \(\ell_\theta,r_\theta\)，取 \(\ell_\theta r_\theta=1\)。这里 \(\ell_\theta\) 是行向量；主特征值单重且严格大于其余特征值的实部。对任意初始分布 \(\nu\)，
\[
 \lim_{T\to\infty}\frac1T\log\mathbb E_\nu e^{\theta A_T}=\psi(\theta).
\]
因为有常数 \(c_1,c_2>0\) 使 \(c_1r_\theta\le {\bf 1}\le c_2r_\theta\)，加权半群保序且 \(e^{T L_\theta}r_\theta=e^{T\psi(\theta)}r_\theta\)，于是夹住了指数增长率。以下省掉固定参数 \(\theta\) 的部分下标。

## 二、从倾斜矩阵得到真正的跃迁率

**定理（Doob 变换和路径比）。** 令 \(R=\operatorname{diag}(r)\)。则
\[
 Q^{\rm dr}=R^{-1}L_\theta R-\psi I
\]
是有限不可约链的生成矩阵。其跃迁率、离开率和平稳分布分别为
\[
 k^{\rm dr}_{ij}=k_{ij}e^{\theta d_{ij}}\frac{r_j}{r_i},
 \qquad \lambda_i^{\rm dr}=\lambda_i+\psi-\theta f_i,
 \qquad \pi_i^{\rm dr}=\ell_i r_i.
\]
若原过程和驱动过程同从 \(\nu\) 开始，时间段 \([0,T]\) 的路径分布满足
\[
 \frac{d\mathbb P^{\rm dr}_\nu}{d\mathbb P_\nu}
   =e^{\theta A_T-T\psi}\frac{r_{X_T}}{r_{X_0}}.
\]

**证明。** 非对角元非负，正边不变；\(L_\theta r=\psi r\) 保证行和为零，所以可从对角元读出新的离开率。另有 \(\ell R Q^{\rm dr}=0\)，且 \(\sum_i\ell_i r_i=1\)，这给出平稳分布。路径密度等于各次跃迁率的乘积乘上 \(e^{-\int_0^T\lambda_{X_t}\,dt}\)；末次跃迁后直到 \(T\) 的停留也包含在积分中。取比后，以 \(e^{\theta d_{ij}}\) 贡献跃迁权，以 \(r_j/r_i\) 贡献首尾相消的比，停留部分为 \(e^{-T\psi+\theta\int_0^T f_{X_t}\,dt}\)。同一初始分布无需补初始比。合并即得所求。

设规范倾斜为 \(d\mathbb P_T^\theta/d\mathbb P_\nu=e^{\theta A_T}/Z_T\)，其中 \(Z_T=\mathbb E_\nu e^{\theta A_T}\)。则
\[
 \frac{d\mathbb P_T^\theta}{d\mathbb P^{\rm dr}_\nu}
   =\frac{r_{X_0}/r_{X_T}}{\mathbb E_\nu^{\rm dr}[r_{X_0}/r_{X_T}]}.
\]
这个比以与 \(T\) 无关的正数上下夹住；因此对同一列路径事件，只要其对数概率除以 \(T\) 的极限存在，另一分布给出同一极限。它并不意味着两种分布对端点有相同的极限，第 5 题给出明确公式。

简单特征值局部可微：特征方程连同固定一个线性归一化条件，对 \((r,\psi)\) 的线性化可逆。具体地，线性化的齐次增量满足 \((L_\theta-\psi I)\delta r=\delta\psi\,r\)；左乘 \(\ell\) 得 \(\delta\psi=0\)，再用单重性和归一化得 \(\delta r=0\)。对 \(L_\theta r_\theta=\psi(\theta)r_\theta\) 求导并左乘 \(\ell_\theta\)，消去 \(r_\theta'\)，得到
\[
 \psi'(\theta)=\ell_\theta L_\theta' r_\theta
 =\sum_i \pi_i^{\rm dr}f_i+\sum_i\sum_{j\ne i}\pi_i^{\rm dr} k^{\rm dr}_{ij}d_{ij}.
\]
这正是平稳驱动过程下 \(A_T\) 的单位时间均值：每条边的平均跃迁次数为 \(T\pi_i^{\rm dr}k^{\rm dr}_{ij}\)，每个状态的平均停留时间为 \(T\pi_i^{\rm dr}\)。

## 三、相对熵给出最大化原理

让 \(\tilde k\) 是与 \(k\) 有相同正边的任意跃迁率，\(\tilde\pi\) 是其平稳分布。设 \(a(\tilde k)\) 是上述 \(A_T\) 在 \(\tilde\pi\) 下的单位时间均值，写
\[
 D(\tilde k\Vert k)=\sum_{i,j:\,k_{ij}>0}
    \tilde\pi_i\left[\tilde k_{ij}\log\frac{\tilde k_{ij}}{k_{ij}}
                    -\tilde k_{ij}+k_{ij}\right].
\]
同从 \(\tilde\pi\) 开始的两条链取路径对数似然比，再在 \(\tilde k\) 链下求期望，跃迁项与停留项分别给出式中的对数项和线性项；因此 \(T D(\tilde k\Vert k)\) 正是长度 \(T\) 的相对熵。每一个方括号都非负，因为 \(s\log(s/t)-s+t\) 对 \(s>0\) 在 \(s=t\) 取严格最小值零。

**定理（稳态路径熵变分式）。** 在上述同正边的速率中，
\[
 \theta a(\tilde k)-D(\tilde k\Vert k)
     =\psi(\theta)-D(\tilde k\Vert k^{\rm dr}).
\]
特别地，左侧的最大值为 \(\psi(\theta)\)，唯一的最大化速率是 \(k^{\rm dr}\)。

**证明。** 作差 \(D(\tilde k\Vert k)-D(\tilde k\Vert k^{\rm dr})\)。跳边对数比是 \(\theta d_{ij}+\log r_j-\log r_i\)。平稳时流入等于流出，故对 \(\tilde\pi_i\tilde k_{ij}\) 求和时，\(\log r_j-\log r_i\) 的贡献为零。离开率差的贡献是 \(\sum_i\tilde\pi_i(\lambda_i-\lambda_i^{\rm dr})=-\psi+\theta\sum_i\tilde\pi_i f_i\)。两部分正好相加为 \(\theta a(\tilde k)-\psi\)。由于 \(\tilde\pi_i>0\)，相对熵率等于零当且仅当每条正边速率都匹配，故最大点唯一。

该结论不需要先假设轨迹大偏差原理。它解释了为什么只给一次跃迁的 \(k_{ij}\) 乘上 \(e^{\theta d_{ij}}\) 通常不对：还要补足随起点和终点改变的 \(r_j/r_i\)。Chetrite 与 Touchette 的[驱动过程论文](https://arxiv.org/abs/1405.5157)及其[变分表示论文](https://arxiv.org/abs/1506.05291)讨论了这一构造及更一般的情形。

## 习题

<div data-mb-exercise="ch15-ex01">

令 \(f_i=c\) 且 \(d_{ij}=u_j-u_i\)。直接给出 \(r,\psi\)，并判断驱动过程是否改动原速率。

</div>

<div data-mb-exercise="ch15-ex02">

在 \(m\geq3\) 个点的环上，每点顺时针速率为 \(a>0\)、逆时针为 \(b>0\)。取相应 \(d=\pm1\) 且 \(f=0\)。求主特征值、驱动速率、驱动平稳分布及平稳驱动电流。

</div>

<div data-mb-exercise="ch15-ex03">

两个状态 \(0,1\) 互跳速率都为 \(1\)，取 \(d=0\)、\(f_0=0,f_1=1\)。求 \(\psi(\theta)\) 和驱动分布的 \(\pi^{\rm dr}_1\)；验证 \(\pi^{\rm dr}_1=\psi'(\theta)\)。

</div>

<div data-mb-exercise="ch15-ex04">

沿用第 2 题，在只允许均匀的替代速率 \((\alpha,\beta)\in(0,\infty)^2\) 时，直接最大化路径熵变分式，不使用主特征向量公式，指出为何是全局唯一极大点。

</div>

<div data-mb-exercise="ch15-ex05">

求规范倾斜下 \((X_0,X_T)\) 在 \(T\to\infty\) 时的极限分布。它在哪个因子上不同于驱动链的端点极限？用第 3 题的链和 \(\theta\ne0\) 给出不相同的理由。

</div>

[本章习题解答](SOLUTIONS.md#第十五章)
