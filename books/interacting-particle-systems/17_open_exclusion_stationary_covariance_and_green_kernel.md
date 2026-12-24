# 第十七章　隔了半条链的两个位置，为什么仍然负相关

两端水库不同，平均占据沿链近似一条直线。若只看单站均值，很容易把这条线解读成一串相互独立的占据概率。实际上两个占据即使远隔许多站，也共享同一条输运通道。这里先算有限链上的准确协方差，再把它们按整个链长累加，看看为什么每一对只是很小的一项，最后却能留下一个不消失的宏观修正。

## 17.1　两位置方程只在相邻时需要补一项

沿用[上一章](16_open_symmetric_exclusion_reservoirs_and_absorbing_duality.md)的开放对称排斥链及量 $r_L,r_R,R,\delta$；$N\ge2$。对 $1\le i<j\le N$，记稳态协方差
$$
C_{ij}=\mathbb E_\pi[\eta_i\eta_j]-m_i m_j .
$$
令 $\mathcal A$ 为“两位置还都在链中”的次随机生成元：一个位置可沿内部边移动到不被另一位置占据的邻站；若 $i=1$，以速率 $\gamma_L$ 杀掉整对；若 $j=N$，以速率 $\gamma_R$ 杀掉整对。这里杀掉整对是把边界外的协方差规定为零的记账方式，不是上一章的两个水库计数真的同时加二。对函数 $w(i,j)$，杀死一项给 $-\gamma_L w(1,j)$ 或 $-\gamma_R w(i,N)$。

**定理 17.1（有限链的长程协方差）。** 记 $L_i=r_L+i-1$、$B_j=r_R+N-j$，则
$$
(\mathcal A C)(i,j)=\delta^2\mathbf 1_{\{j=i+1\}},\qquad
C_{ij}=-\frac{\delta^2L_i B_j}{R-1}\qquad (i<j). \tag{17.1}
$$

**证明。** 先把 $(i,j)$ 的占据乘积送入原链生成元。内部不会将一个位置跳到另一个已占位置，所以非相邻移动和相邻时许可的外移作用为两位置的内部生成元。若在左边界有一个位置，平均重抽贡献 $\gamma_L(\alpha m_j-\mathbb E_\pi[\eta_1\eta_j])$，右边类似。再用单点平衡分别演化 $m_i,m_j$ 的乘积。在非阻塞项和水库项相减后，边界只留下对 $C$ 的杀项，因为其仿射的 $\alpha m_j$、$\beta m_i$ 部分相消。若两位置相邻，单站乘积的方程额外含两次跨这条边的均值变化，和为
$$
(m_j-m_i)m_j+(m_i-m_j)m_i=(m_j-m_i)^2=\delta^2 .
$$
真正的两位置交换对乘积无效，故相减后的稳态方程是 $0=\mathcal A C-\delta^2\mathbf1_{\{j=i+1\}}$。

核对解时取 $w(i,j)=L_i B_j$。在非相邻处，每一位置的内部二阶差为零；到左端时，杀项替代缺失的外移项，且 $-\gamma_L L_1 B_j=-B_j$，正好等于让 $i$ 向左一格时 $w$ 的改变量。到右端，$-\gamma_R L_i B_N=-L_i$ 也同理。相邻时只剩两项外移（可能是杀项），其和为 $-(B_j+L_i)=-(R-1)$。因此 (17.1) 写出的 $C$ 满足方程。唯一性来自杀死后的两位置过程：从任意内部状态都有一条带正速率的路径使左位置被左库杀死，有限状态和同样的共同概率下界给生存概率趋零。若 $\mathcal A w=0$，则 $w=e^{t\mathcal A}w$，其范数不超过 $\|w\|_\infty$ 乘最大生存概率，故 $w=0$。

若 $\alpha\ne\beta$，(17.1) 对每对 $i\ne j$ 都严格为负。固定接触速率并取宏观相隔时，$C_{ij}$ 通常是 $1/N$ 量级，不会只局限于紧挨的两站。相邻项是负相关的来源，传播范围却由整个链上的两位置算子决定。

## 17.2　宏观读数中，许多小负项合成一个 Green 核

取连续的实测试函数 $\varphi,\psi$，令 $x_i=i/(N+1)$，
$$
Y_N(\varphi)=\frac1{\sqrt N}\sum_{i=1}^N\varphi(x_i)(\eta_i-m_i),\qquad
m(x)=\alpha+(\beta-\alpha)x .
$$
同一个稳态配置同时用于两份线性观测。固定 $\gamma_L,\gamma_R$，有如下二阶极限。

**定理 17.2（局部方差与非局部修正）。** 记 $\Delta=\beta-\alpha$，令
$$
G(x,y)=\min(x,y)\,[1-\max(x,y)].
$$
则
$$
\begin{aligned}
\lim_{N\to\infty}\operatorname{Cov}_\pi(Y_N(\varphi),Y_N(\psi))
={}&\int_0^1\varphi(x)\psi(x)m(x)[1-m(x)]\,dx\\
 &-\Delta^2\int_0^1\int_0^1\varphi(x)G(x,y)\psi(y)\,dx\,dy .
\end{aligned} \tag{17.2}
$$

**证明。** 对 $i=j$，$\eta_i$ 是零一变量，所以方差为 $m_i(1-m_i)$。由 (16.1)，$m_i-m(x_i)$ 在全体站点上一致趋零，故对角和是第一项的 Riemann 近似。对 $i<j$，
$$
NC_{ij}=-\Delta^2\,
\frac{(L_i/N)(B_j/N)}{(R/N)^2((R-1)/N)} .
$$
分母趋一，分子在各站对上一致趋于 $x_i(1-x_j)$，$i>j$ 由对称性给同一 $G$。于是非对角和是第二项的二维 Riemann 近似；略去对角只去掉 $O(N)$ 项，而权重为 $N^{-2}$。这证明了二阶量的极限，并未证明随机变量 $Y_N$ 的分布收敛或极限为高斯。

固定 $y$，$G(\cdot,y)$ 在端点为零、在 $y$ 两边各自仿射，斜率在 $y$ 跳降一，故是区间 Dirichlet 算子 $-d^2/dx^2$ 的 Green 核。取相同测试函数时，若 $w(x)=\int_0^1G(x,y)\varphi(y)\,dy$，则 $-w''=\varphi$、$w(0)=w(1)=0$，所以非局部积分 $\int \varphi w=\int |w'|^2\ge0$。这比“每一个 $C_{ij}$ 都为负”还更合适：即使测试函数本身换号，极限中的该项仍是从独立近似方差扣去的非负量。完整的驻态大偏差与跨点相关可参阅 [Derrida、Lebowitz 与 Speer](https://arxiv.org/abs/cond-mat/0109346)；这里的推导只用有限矩方程与连续核极限。

## 习题

<div data-mb-exercise="ch17-ex01">

**习题 17.1。** 取 $N=3,\gamma_L=\gamma_R=1,\alpha=1/4,\beta=3/4$。求三对不同位置的协方差、三个单点方差，并求总粒子数的方差。

</div>

<div data-mb-exercise="ch17-ex02">

**习题 17.2。** 对 $N=2$、任意正 $\gamma_L,\gamma_R$，不先套用 (17.1) 的闭式，直接从两位置的杀项和源解单个协方差。再验证这与一般式一致。

</div>

<div data-mb-exercise="ch17-ex03">

**习题 17.3。** 取 $\varphi=\psi=1$，求总粒子数除以 $\sqrt N$ 后的方差极限。给出它与将各站当作独立时的差，并在 $\alpha=1/4,\beta=3/4$ 时算成分数。

</div>

<div data-mb-exercise="ch17-ex04">

**习题 17.4。** 取 $\varphi=\psi=\sin(\pi x)$。不从二维积分硬算，而从 Green 方程求出非局部方差修正；再解释两库相同时为何不再有此项。

</div>

<div data-mb-exercise="ch17-ex05">

**习题 17.5。** 若改让 $r_L/N\to a$、$r_R/N\to b$，其中 $a,b>0$，由有限链公式求 $NC_{ij}$ 的宏观极限。将它写成斜率平方乘以一个 Green 核，验证该核关于第一变元满足 $G(0,y)=a\,\partial_x G(0,y)$、$G(1,y)=-b\,\partial_x G(1,y)$。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
