# 第六十章　用标量方程判断交换 Banach 代数里的元素能否求逆

上一章利用预解积分定义了有界算子的全纯演算。对于交换的运算系统，还能采取另一条路线：允许所有保持加法和乘法的标量观察，把抽象元素送到复数，利用这些数判断原元素的可逆性及谱半径。这里的观察不是任意线性泛函，必须同时尊重乘法。本章从极大理想构造所有这样的标量观察，证明谱恰是它们读取到的数值集合。最后将结论应用于绝对可和的双边 Fourier 系数，得到倒数仍具有绝对收敛 Fourier 级数的 Wiener 定理，并讨论指数加权的精确变体。

## 60.1 交换 Banach 代数与字符

以下 $\mathfrak A$ 为非零、复、交换、带单位的 Banach 代数，即乘法结合、分配且
$$
 \|ab\|\le\|a\|\|b\|,\qquad \|1\|=1.
$$
元素的谱定义为 $\sigma_{\mathfrak A}(a)=\{\lambda\in\mathbb C:\lambda1-a\text{ 不可逆}\}$。Neumann 级数与第十五章的论证完全平行：若 $\|b\|<1$，则
$$
 (1-b)^{-1}=\sum_{n=0}^\infty b^n.
$$
这给出可逆元素集合是开集，谱闭且位于半径为 $\|a\|$ 的闭圆盘内。

**引理 60.1（复 Banach 代数的谱非空与除代数定理）。** 任何带单位非零复 Banach 代数中的元素均有非空谱（这里不需交换）。若其每个非零元素都可逆，则该代数仅由单位的复数倍组成。

**证明。** 若某元素 $a$ 的谱为空，$R(z)=(z1-a)^{-1}$ 就是整的代数值函数。其全纯性由预解点附近的 Neumann 级数给出；大 $|z|$ 时 $\|R(z)\|\le 1/(|z|-\|a\|)$，故趋于零。对任意连续线性泛函 $\Lambda$，标量函数 $\Lambda(R(z))$ 整且趋零，由 Liouville 定理恒为零。Hahn–Banach 分离点推出 $R(z)=0$，与它是逆元矛盾。因此选 $\lambda\in\sigma(a)$。若代数中每个非零元素都可逆，则 $\lambda1-a$ 不可逆迫使它为零，即 $a=\lambda1$。证毕。

称 $\chi:\mathfrak A\to\mathbb C$ 为字符，若它是非零复线性映射，且
$$
 \chi(ab)=\chi(a)\chi(b).
$$
它自动满足 $\chi(1)=1$，因为 $\chi(1)\chi(a)=\chi(a)$ 对某个 $\chi(a)\ne0$ 成立。

**命题 60.2（字符自动连续）。** 任意字符满足
$$
 \chi(a)\in\sigma_{\mathfrak A}(a),\quad|\chi(a)|\le\|a\|,
 \qquad \|\chi\|=1.
$$

**证明。** 若 $\chi(a)1-a$ 可逆，则对逆恒等式应用 $\chi$ 得 $0\cdot\chi((\chi(a)1-a)^{-1})=1$，矛盾。所以字符值属于谱，由谱的范数界得 $|\chi(a)|\le\|a\|$。字符在单位上等于一，因而范数恰为一。证毕。

定义字符时并未要求连续。连续性是乘法结构和 Banach 完备性共同产生的结论。

## 60.2 从极大理想得到所有字符

理想指线性子空间 $J\subset\mathfrak A$，且对任意 $a\in\mathfrak A,b\in J$ 有 $ab\in J$。真理想不含单位。极大真理想是不能再真扩大为其他真理想的理想。

**引理 60.3（极大真理想闭合）。** 任意真理想的闭包仍为真理想，从而每个极大真理想必闭。

**证明。** 乘法的连续性保证闭包仍为理想。如果闭包包含单位，则理想中存在元素 $b$ 满足 $\|1-b\|<1$；Neumann 级数给 $b$ 可逆。由理想性质，$b^{-1}b=1$ 就属于原理想，矛盾。极大性迫使其等于闭包。证毕。

**定理 60.4（字符与极大理想一一对应）。** 每个极大真理想 $J$ 是某个唯一字符 $\chi_J$ 的核；每个字符的核也是极大真理想。

**证明。** 闭理想的商代数 $\mathfrak A/J$ 在商范数下是 Banach 代数。它的单位非零，单位范数至多为一，结合范数次乘性恰为一。对任何非零商元素 $a+J$，$a\notin J$，由极大性有 $J+a\mathfrak A=\mathfrak A$。特别存在 $b\in\mathfrak A$ 与 $j\in J$ 满足 $ab+j=1$；在商代数中 $b+J$ 是双侧逆，交换性在这一步至关重要。因此该商为复 Banach 除代数。引理 60.1 使其每个元素唯一地写为 $\lambda(1+J)$。定义 $\chi_J(a)=\lambda$，立得线性、乘法性及核恰为 $J$。唯一性来自单位值归一化。反之，非零字符的像为 $\mathbb C$，故其商代数同构于域 $\mathbb C$，没有非零真理想，于是核极大。证毕。

并非所有代数都有预先给出的具体字符公式。以上构造保证了交换性、单位和完备性足以使所需字符存在，并说明极大真理想是正确的寻找对象。

## 60.3 Gelfand 变换与谱半径

将全部字符组成的集合记为 $\mathcal M(\mathfrak A)$。定义 Gelfand 变换
$$
 \widehat a(\chi)=\chi(a),\quad\chi\in\mathcal M(\mathfrak A).
$$

**定理 60.5（字符值给出完整谱）。** 对任意 $a\in\mathfrak A$，
$$
 \sigma_{\mathfrak A}(a)=\{\chi(a):\chi\in\mathcal M(\mathfrak A)\}.
 \tag{60.1}
$$
因此 $a$ 可逆当且仅当所有字符值都不为零，且 $\sup_\chi|\widehat a(\chi)|=r_{\mathfrak A}(a)$。

**证明。** 字符值属于谱已由命题 60.2 证明。反向令 $\lambda\in\sigma_{\mathfrak A}(a)$。主理想 $(a-\lambda1)\mathfrak A$ 为真理想，否则其中有单位，从而 $a-\lambda1$ 可逆。包含该真理想的真理想族按包含关系排序，任意链的并仍为真理想（因为若并中有单位，某成员已含单位），所以 Zorn 引理保证存在包含它的极大真理想 $J$。定理 60.4 给 $\chi_J(a-\lambda1)=0$，即 $\chi_J(a)=\lambda$。完成等式；其余结论由谱定义直接得到。证毕。

令字符集带逐点收敛拓扑。由命题 60.2 它位于复对偶闭单位球内，条件 $\chi(1)=1$ 及 $\chi(ab)=\chi(a)\chi(b)$ 都在弱星拓扑下闭，故由[第二十三章定理 23.1](23_banach_alaoglu_goldstine_and_reflexivity.md)得紧性。Gelfand 变换是从 $\mathfrak A$ 到 $C(\mathcal M(\mathfrak A))$ 的保单位收缩代数同态。但并不一定单射或保范数。例如对偶数代数 $\{a+b\varepsilon:a,b\in\mathbb C,\varepsilon^2=0\}$，配范数 $|a|+|b|$，任何字符必使 $\chi(\varepsilon)^2=0$，故只读取常数项。非零元素 $\varepsilon$ 的 Gelfand 变换恒零。这里没有丢失谱信息，却丢失了幂零结构，这与上一章 Jordan 块需要函数导数的事实相呼应。

## 60.4 双边绝对和卷积与 Wiener 定理

设 $\mathfrak A=\ell^1(\mathbb Z)$，即满足 $\sum_{n\in\mathbb Z}|a_n|<\infty$ 的复双边序列空间，乘法为卷积
$$
 (a*b)_n=\sum_{k\in\mathbb Z}a_kb_{n-k}.
$$
加法逐项，单位为 $\delta_0$，由绝对收敛和求和换序得 $\|a*b\|_1\le\|a\|_1\|b\|_1$ 及结合、交换律。$\ell^1$ 完备，故为前述代数。记 $u=\delta_1$，其逆元为 $\delta_{-1}$，两者范数均为一。

**定理 60.6（Wiener 绝对收敛 Fourier 级数取逆）。** 若
$$
 F(e^{it})=\sum_{n\in\mathbb Z}a_ne^{int},\quad
 \sum_n|a_n|<\infty
$$
在整个单位圆周上无零点，则存在绝对可和的双边系数 $b_n$，使
$$
 \frac1{F(e^{it})}=\sum_{n\in\mathbb Z}b_ne^{int}.
$$
反过来，若有这样的卷积逆或逐点倒数，则 $F$ 必然处处无零。

**证明。** 若 $\chi$ 为字符，设 $\zeta=\chi(u)$。由 $u$ 与其逆的范数均为一，
$$
 |\zeta|\le1,\qquad |\zeta|^{-1}=|\chi(u^{-1})|\le1,
$$
于是 $|\zeta|=1$。由有限 Laurent 多项式稠密和字符连续，必有 $\chi(a)=\sum_n a_n\zeta^n$。反向若 $|\zeta|=1$，该式定义连续、保单位的乘法线性泛函；乘法保持由绝对收敛的双重和换序给出。因此字符恰好由圆周上的点参数化。定理 60.5 说明 $a$ 可逆恰当 $F$ 在圆周上无零点。取逆元 $b$，逐点应用字符得到 $F(\zeta)\sum_n b_n\zeta^n=1$，绝对收敛由 $b\in\ell^1$ 保证。反向由等式立即成立。证毕。

普通连续函数在无零时也有连续倒数，但这里证明了更强的结论：倒数的 Fourier 系数仍绝对可和。这个更强的函数类并非由连续性单独给出。

## 60.5 指数加权时，字符从圆周扩大为闭环域

对固定 $\rho>1$，定义
$$
 \mathfrak A_\rho=\{a:\|a\|_\rho=\sum_{n\in\mathbb Z}|a_n|\rho^{|n|}<\infty\}.
$$
由 $\rho^{|n+m|}\le\rho^{|n|}\rho^{|m|}$ 得卷积次乘性；加权空间等距同构于普通 $\ell^1$ 作为 Banach 空间，故仍完备。

**推论 60.7（加权卷积的精确逆闭域）。** 对 $a\in\mathfrak A_\rho$，其卷积逆属于 $\mathfrak A_\rho$ 当且仅当 Laurent 级数 $F(z)=\sum_n a_nz^n$ 在闭环域 $\rho^{-1}\le|z|\le\rho$ 上无零点。

**证明。** 生成元 $u$ 与其逆的范数都是 $\rho$。同样由命题 60.2，字符值 $\zeta$ 必满足 $\rho^{-1}\le|\zeta|\le\rho$。反之环域内每个 $\zeta$ 均定义字符，因为 $|\zeta^n|\le\rho^{|n|}$ 保证绝对收敛，卷积乘法由绝对换序保证。有限 Laurent 多项式在加权范数下仍稠密，故全部字符都已列出。定理 60.5 完成可逆性判据。证毕。

因此单位圆上的无零条件通常不够控制指定的指数系数权重。例如 $F(z)=1-\alpha z$，$0<\alpha<1$，在单位圆上无零，普通逆系数为 $\alpha^n$（$n\ge0$），但要求加权逆属于 $\mathfrak A_\rho$ 就必须有 $\alpha\rho<1$，恰与其零点 $z=1/\alpha$ 是否落在闭环域之外一致。

## 习题

<div data-mb-exercise="ch60-ex01">

**60.1** 对 $\mathfrak A=\mathbb C^2$ 逐坐标乘法、最大值范数，求全部字符以及元素 $(a,b)$ 的谱与可逆条件。

</div>

<div data-mb-exercise="ch60-ex02">

**60.2** 对偶数代数中 $a+b\varepsilon$ 且 $\varepsilon^2=0$，直接求逆元（存在时），并用字符求谱。说明此例的 Gelfand 变换为何不保范数。

</div>

<div data-mb-exercise="ch60-ex03">

**60.3** 在普通卷积代数中，求 $a=\delta_0-\alpha\delta_1$（$|\alpha|<1$）的逆及其 $\ell^1$ 范数，并计算它的谱。

</div>

<div data-mb-exercise="ch60-ex04">

**60.4** 在 $\mathfrak A_2$ 中，判断 $1-z/3$、$1-z/2$、$1-3z/4$ 对应元素是否可逆。若可逆，计算其逆的加权范数；若不可逆，指出对应字符。

</div>

<div data-mb-exercise="ch60-ex05">

**60.5** 对普通卷积代数中的 $a=3\delta_0-\delta_1-\delta_{-1}$，判断其可逆性，并直接构造形如 $b_n=Cq^{|n|}$ 且 $0<q<1$ 的逆元。核对加权逆属于哪些 $\mathfrak A_\rho$。

</div>

[本章习题解答](SOLUTIONS.md#第六十章)
