# 第一章　共轭类上怎样保留乘法的概率

把三个位置上的换位只记成同一类，便忘掉了具体交换哪两个位置。做两次换位时，若恰好选中同一个换位，乘积是单位元。若两次选的不同，乘积会循环移动三个位置。因此仅凭输入属于哪一类，还无法确定输出唯一落在哪一类。但可以在每个类里均匀选择，让各个输出类获得确定的概率。接下来要检查这种概率乘法仍能按任意括号次序计算。

## 1.1 把类上的点质量提升为均匀选择

设 $G$ 是有限群，单位元为 $e$。记 $\mathcal C$ 为它的共轭类集合，$\pi:G\to\mathcal C$ 把元素送到所属类。以 $m_C$ 记在类 $C$ 上均匀分布的概率，以 $\delta_C$ 记在类空间单点 $C$ 上的点质量。若两个独立群元素服从测度 $m,n$，乘积的分布记为 $m*n$，即

$$
(m*n)(\{g\})=\sum_{xy=g}m(\{x\})n(\{y\}).
$$

这个卷积也由双线性定义到有限复测度，结合律来自群的结合律。定义类空间的卷积

$$
\delta_C\star\delta_D=\pi_*(m_C*m_D).
$$

右边是在 $\mathcal C$ 上的概率。对一般测度按双线性扩展，相当于先随机选类，再在类内均匀取元素。

**定理 1.1（有限共轭类卷积）。** 上述 $\star$ 结合且交换，单位为 $\delta_E$，其中 $E=\{e\}$。逆元素诱导对合 $C\mapsto C^{-1}$，且 $\delta_C\star\delta_D$ 的支撑含 $E$，恰当 $D=C^{-1}$。此时它在 $E$ 的质量等于 $1/|C|$。

**证明。** 定义提升 $L\eta=\sum_C\eta(\{C\})m_C$。它将类测度一一对应到共轭不变测度，因为共轭不变意味着同一个类内的每点质量相同。若 $m,n$ 共轭不变，独立乘积的分布也共轭不变，因为固定 $g$ 的共轭同时作用于两个因子时，两个原分布都保持。因此

$$
L(\eta\star\zeta)=(L\eta)*(L\zeta).
$$

由 $L$ 单射和群上结合律，类卷积结合。任一共轭不变测度 $m$ 与每个点质量 $\delta_g$ 可交换。确切地说，若 $X$ 按 $m$ 取值，$gX=(gXg^{-1})g$ 与 $Xg$ 具有同一分布。对有限测度由线性延伸，故类卷积交换。单位由群的单位推出。

取倒数将 $m_C$ 送到 $m_{C^{-1}}$，也把乘积的次序反过来，因此它给类空间一个对合。对于 $x\in C$、$y\in D$，$xy=e$ 当且仅当 $y=x^{-1}$。若 $D\ne C^{-1}$，这样的成对选择不存在。若 $D=C^{-1}$，每个 $x$ 对应恰好一个 $y$，在 $|C|^2$ 种等概率选择中有 $|C|$ 种满足要求。$\square$

这给出一个有限交换超群。这里的乘积是紧支撑的概率，有限离散拓扑下乘积测度和支撑对输入的连续性直接成立。单位与对合在定理中已核对。若 $G$ 为交换群，每个共轭类是单点，卷积就恢复普通群乘法。

## 1.2 不变分布与三个类的乘法表

群上的均匀概率 $m_G$ 与任意概率卷积仍为 $m_G$，因为每次左乘或右乘只是在排列群元素。于是它的推前

$$
\omega(\{C\})=\frac{|C|}{|G|}
$$

满足 $\delta_C\star\omega=\omega$ 对所有 $C$ 成立，称为归一化 Haar 测度。若概率 $\eta$ 对所有这样的平移也不变，先将其与 $\omega$ 卷积。由 $\eta$ 的不变性得 $\omega\star\eta=\eta$，由 $\omega$ 的不变性又得 $\omega\star\eta=\omega$，因此归一化 Haar 测度唯一。

取 $G=S_3$。令 $E,T,C$ 分别表示单位元类、三个换位组成的类和两个三循环组成的类。两次换位共九种，三种相同换位给单位元，其余给三循环。换位乘三循环是奇置换，故落在换位类。三循环的两种元素互为逆，共四种配对，两个乘积为单位元，另两个为三循环。所以

$$
\delta_T\star\delta_T=\tfrac13\delta_E+\tfrac23\delta_C,\qquad
\delta_T\star\delta_C=\delta_T,\qquad
\delta_C\star\delta_C=\tfrac12\delta_E+\tfrac12\delta_C.
$$

Haar 概率在 $(E,T,C)$ 上依次为 $(1/6,1/2,1/3)$。

## 1.3 从概率乘法解出三个频率

称 $\chi:\mathcal C\to\mathbb C$ 为本例的特征函数，若 $\chi(E)=1$、$\chi(C^{-1})=\overline{\chi(C)}$，且对任两类 $C_1,C_2$ 有

$$
\int_{\mathcal C}\chi\,d(\delta_{C_1}\star\delta_{C_2})
=\chi(C_1)\chi(C_2).
$$

在 $S_3$ 中，各类都满足逆类等于自身，因此特征函数为实函数。写 $x=\chi(T)$、$y=\chi(C)$，根据卷积表须满足

$$
x^2=\tfrac13+\tfrac23 y,\qquad xy=x,\qquad
y^2=\tfrac12+\tfrac12y .
$$

若 $x=0$，第一式给 $y=-1/2$，另两式随之成立。若 $x\ne0$，第二式给 $y=1$，第一式给 $x=\pm1$，也都满足第三式。故三组特征函数的坐标为

$$
\chi_0=(1,1,1),\qquad \chi_1=(1,-1,1),\qquad
\chi_2=(1,0,-1/2).
$$

用内积 $\langle f,g\rangle_\omega=\sum_D f(D)\overline{g(D)}\omega(\{D\})$，代入三个权重得到 $\langle\chi_0,\chi_1\rangle_\omega=1/6-1/2+1/3=0$，$\langle\chi_0,\chi_2\rangle_\omega=\langle\chi_1,\chi_2\rangle_\omega=1/6-1/6=0$。三个范数平方分别为 $1,1,1/4$，故它们构成正交基。对测度 $\eta$ 定义 $\widehat\eta(j)=\int\chi_j\,d\eta$。由特征等式的双线性延伸，

$$
\widehat{\eta\star\zeta}(j)=\widehat\eta(j)\widehat\zeta(j).
$$

若将 $\eta$ 写成密度 $f$ 乘 Haar 测度，则 $\widehat\eta(j)=\langle f,\chi_j\rangle_\omega$，而密度的展开系数为 $\widehat\eta(j)/\|\chi_j\|_\omega^2$。这个有限计算给出了卷积的对角化。下一章将用欧氏平移不变性得到一个连续的乘法公式。

## 习题

<div data-mb-exercise="hypergroup-01-01">

**1.1** 对任意有限群的共轭类 $D$，给出 $\delta_D\star\delta_{D^{-1}}$ 在单位类上的质量。若群交换，逐项说明此卷积在哪个单点上取到全部质量。

</div>

<div data-mb-exercise="hypergroup-01-02">

**1.2** 在 $S_3$ 的例子里，计算 $\delta_T\star(\delta_E+\delta_T)/2$，并与 Haar 权重比较。

</div>

<div data-mb-exercise="hypergroup-01-03">

**1.3** 从单位类开始，每次乘以一份独立的均匀三循环。求 $n$ 步后单位类质量，并说明为何换位类始终没有质量。

</div>

<div data-mb-exercise="hypergroup-01-04">

**1.4** 取 Haar 密度 $f=\mathbf1_{\{C\}}$。求 $\langle f,\chi_j\rangle_\omega$，用特征函数重构 $f$，并在三个类上验算。

</div>

<div data-mb-exercise="hypergroup-01-05">

**1.5** 令 $\eta=(\delta_E+\delta_T)/2$。对整数 $n\ge1$，求 $\eta^{\star n}$ 相对 $\omega$ 的密度，并计算两概率的总变差距离 $d_{\mathrm{TV}}(\eta^{\star n},\omega)=\tfrac12\sum_D|\eta^{\star n}(\{D\})-\omega(\{D\})|$。

</div>
