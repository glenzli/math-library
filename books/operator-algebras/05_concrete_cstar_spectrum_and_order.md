# 第五章　在算子子代数里取逆和开方

在所有有界算子中，一个算子可能有逆。但如果手头只允许用一小族算子，逆还在这族里面吗？例如，多项式是一个代数，在 $[0,1]$ 上乘以 $1+x$ 的算子也来自多项式；它的逆却是乘以 $1/(1+x)$，不是乘以多项式。只要求对加法、乘法封闭，看来还不够。

这一章给这族算子加上两条条件：可以取伴随，也可以取算子范数极限。我们会看到，只要含有环境空间里的同一个单位，已存在的逆就不会跑出这族算子。对自伴算子做连续函数演算，结果也留在其中。后面定义态时所需的正平方根，就是这一原则的第一个用途。

## 5.1 范数、伴随与正序

以下设 $H\ne\{0\}$ 为复 Hilbert 空间，沿用第一章的约定：内积对第二个变量线性。记 $\mathcal B(H)$ 为 $H$ 上的有界复线性算子，单位为 $I$，范数为 $\|T\|=\sup_{\|x\|=1}\|Tx\|$。由 Hilbert 空间 Riesz 表示，伴随由 $\langle Tx,y\rangle=\langle x,T^*y\rangle$ 唯一确定。范数可写成
$$
\|T\|=\sup_{\|x\|=\|y\|=1}|\langle x,Ty\rangle|.
$$
对固定的 $y$，这个式子来自 Cauchy–Schwarz 不等式，并在 $Ty\ne0$ 时取 $x=Ty/\|Ty\|$ 达到相应的上界。故 $\|T^*\|=\|T\|$。又因 $\langle x,T^*Tx\rangle=\|Tx\|^2$，对单位向量取上确界可得 $\|T\|^2\le\|T^*T\|$；反向由乘积范数估计得到。所以第一章的 $C^*$ 恒等式在这里仍成立。

**定义 5.1（具体含幺 $C^*$ 代数）。** 一个复线性子空间 $\mathcal A\subseteq\mathcal B(H)$，若含有 $I$、对乘积与伴随封闭，且在算子范数下为闭集，就称它为具体含幺 $C^*$ 代数。这里“含幺”明确指与 $\mathcal B(H)$ 使用同一个单位，而不只是子代数另有一个自己的单位。

对 $S=S^*\in\mathcal B(H)$，若 $\langle x,Sx\rangle\ge0$ 对每个 $x$ 都成立，就写 $S\ge0$；两个自伴算子之间用 $S\le T$ 表示 $T-S\ge0$。“正”始终允许核非零。

**引理 5.2（半正内积的 Cauchy–Schwarz）。** 设 $q$ 是一个复向量空间上的 Hermite 半线性形式，对第二变量线性且 $q(x,x)\ge0$。则
$$
|q(x,y)|^2\le q(x,x)q(y,y).
$$
特别地，若 $0\le S\le cI$，其中 $c\ge0$，则 $\|S\|\le c$。

**证明。** 当 $q(x,x)>0$ 时，在 $q(y-tx,y-tx)\ge0$ 中取 $t=q(x,y)/q(x,x)$，展开即得所需不等式。若 $q(x,x)=0$ 且 $q(x,y)\ne0$，取很短的复数 $t$ 使 $tq(x,y)$ 为负实数，则 $q(x+ty,x+ty)=2\operatorname{Re}(tq(x,y))+|t|^2q(y,y)<0$，矛盾。故这时 $q(x,y)=0$，不等式也成立。对 $q(x,y)=\langle x,Sy\rangle$ 应用该估计，有 $|\langle x,Sy\rangle|\le c\|x\|\|y\|$；用算子范数的双向量公式得结论。

## 5.2 为什么逆留在子代数

对 $T\in\mathcal A$，写 $\sigma_{\mathcal A}(T)=\{\lambda\in\mathbb C:T-\lambda I\text{ 在 }\mathcal A\text{ 中没有双侧逆}\}$，称为相对于 $\mathcal A$ 的谱。直接从定义可知 $\sigma_{\mathcal B(H)}(T)\subseteq\sigma_{\mathcal A}(T)$：在子代数里有逆，拿到环境空间仍是逆。反方向需要知道如何只用 $\mathcal A$ 中的运算取逆。

**定理 5.3（逆封闭与谱不变性）。** 设 $\mathcal A\subseteq\mathcal B(H)$ 为具体含幺 $C^*$ 代数。若 $T\in\mathcal A$ 在 $\mathcal B(H)$ 中可逆，则 $T^{-1}\in\mathcal A$。因此对每个 $T\in\mathcal A$，
$$
\sigma_{\mathcal A}(T)=\sigma_{\mathcal B(H)}(T).
$$

**证明。** 令 $P=T^*T$、$M=\|T\|^2>0$、$\delta=\|T^{-1}\|^{-2}>0$。对任意 $x$，从 $\|Tx\|\le\|T\|\|x\|$ 与 $\|x\|\le\|T^{-1}\|\|Tx\|$ 得
$$
\delta I\le P\le M I.
$$
因此 $R=I-P/M\in\mathcal A$，并且 $0\le R\le(1-\delta/M)I$。引理 5.2 给出 $\|R\|\le1-\delta/M<1$。于是
$$
S=\frac1M\sum_{n=0}^{\infty}R^n
$$
在算子范数下收敛，因每项都在 $\mathcal A$ 且 $\mathcal A$ 闭，有 $S\in\mathcal A$。将有限几何和乘以 $P=M(I-R)$，再取极限，得 $PS=SP=I$。所以 $T^{-1}=P^{-1}T^*=ST^*$：右边乘以 $T$ 得 $I$，再使用已知的环境逆即可确认。将此结论用于 $T-\lambda I$，就得到谱不变性。

这里先用伴随把 $T$ 转换成正算子 $P$，再把 $P$ 缩放成离单位足够近的算子。这并不是说只要 $T^*T$ 可逆，$T$ 就必可逆。例如在 $\ell^2(\mathbb N_+)$ 上把基向量 $e_j$ 送到 $e_{j+1}$ 的移位满足 $T^*T=I$，但 $e_1$ 不在它的值域。上面用环境中的**双侧逆**从左逆识别出 $T^{-1}$。

## 5.3 连续演算为什么也留在里面

固定 $h=h^*\in\mathcal A$，记 $K=\sigma_{\mathcal A}(h)=\sigma_{\mathcal B(H)}(h)$。用《泛函分析》第十六章命题 16.1 和定理 16.4 的自伴算子连续函数演算：$K$ 为非空实紧集；对每个 $f\in C(K)$，若多项式 $p_n$ 在 $K$ 上一致趋于 $f$，则 $p_n(h)$ 在算子范数下趋于 $f(h)$。这个对应保持加法、复数倍、乘积、单位和伴随，并满足 $\|f(h)\|=\max_{t\in K}|f(t)|$，$\sigma(f(h))=f(K)$。函数非负时所得算子为正，反向也成立。所引章节的内积线性变量约定不同；取共轭可换成这里的约定，伴随算子不变。

**命题 5.4（单个自伴元生成的代数）。** 含 $h$ 的最小具体含幺 $C^*$ 子代数为
$$
C^*(I,h)=\{f(h):f\in C(K)\}.
$$
其中 $f\mapsto f(h)$ 是等距、保单位、保乘法、保星的双射。因此，若 $f$ 在 $K$ 上没有零点，则 $f(h)^{-1}=(1/f)(h)$ 已经属于 $C^*(I,h)$。

**证明。** 右边由连续演算规则知为含单位及 $h$ 的星子代数。由于对应等距且 $C(K)$ 完备，它的像在算子范数下闭。反过来，任一含 $I,h$ 的范数闭星子代数都含每个多项式 $p_n(h)$，于是也含其范数极限 $f(h)$。这就给出了最小性和元素描述。等距保证单射；逆公式由乘积规则直接得到。

**推论 5.5（同一种正性，两种检验）。** 对 $S=S^*\in\mathcal A$，以下三件事等价：$S\ge0$；$\sigma_{\mathcal A}(S)\subseteq[0,\infty)$；存在 $a\in\mathcal A$ 使 $S=a^*a$。当它们成立时，$S$ 在 $\mathcal A$ 内有唯一正平方根。

**证明。** 将连续演算的正性判据用于 $f(t)=t$，得前两项等价。若谱非负，$\sqrt{t}$ 在谱上连续，命题 5.4 给出 $R=(t\mapsto\sqrt t)(S)\in\mathcal A$。由乘法规则与正性，$R\ge0$ 且 $R^*R=R^2=S$。唯一性是环境空间中正平方根的唯一性，见《泛函分析》推论 16.5。最后，$a^*a$ 的二次型是 $\|ax\|^2$，总是非负。

**命题 5.6（保星的含幺映射自动收缩）。** 设 $\mathcal A,\mathcal B$ 都为具体含幺 $C^*$ 代数。若 $\rho:\mathcal A\to\mathcal B$ 复线性，保持乘积、伴随及单位，则它保持正序，且 $\|\rho(a)\|\le\|a\|$ 对每个 $a\in\mathcal A$ 成立。

**证明。** 对 $S\ge0$，由推论 5.5 取 $S=a^*a$，则 $\rho(S)=\rho(a)^*\rho(a)\ge0$；线性使它保正序。对任意 $a$，由定义有 $a^*a\le\|a\|^2I$，所以 $\rho(a)^*\rho(a)\le\|a\|^2I$。将这个序不等式用于单位向量，再取上确界，得到范数估计。这里没有先假设 $\rho$ 连续。

## 5.4 一个谱点找不到特征向量

**例题 5.7（收敛对角列）。** 在 $H=\ell^2(\mathbb N_+)$ 上令 $\mathcal A$ 为所有有收敛对角列的对角算子。取 $D=\operatorname{diag}(d_n)$，其中 $d_n=2+(-1)^n/n$。求它的谱，并判断极限值 $2$ 是否为特征值。求 $D^{-1}$ 与 $D^{1/2}$，并说明为什么二者留在 $\mathcal A$。

**解。** 对角算子的范数是对角项绝对值的上确界：上界由逐项平方求和给出，下界由各标准基向量给出。于是算子范数下的对角列收敛就是一致收敛；一致极限仍是收敛序列，因为尾部的 Cauchy 性可由一条一致逼近的收敛序列控制。对角列逐项相乘或共轭也保持收敛，且单位列恒为 $1$，所以 $\mathcal A$ 是具体含幺 $C^*$ 代数。

若 $\lambda$ 不在 $\{d_n:n\ge1\}\cup\{2\}$ 内，它离这集合有正距离，$\big((d_n-\lambda)^{-1}\big)_n$ 有界且收敛，给出 $D-\lambda I$ 的逆。若 $\lambda=d_n$，则 $e_n$ 是特征向量。若 $\lambda=2$，$\|(D-2I)e_n\|=1/n\to0$，若有有界逆则会违背 $\|e_n\|=1$。然而每个 $d_n\ne2$，所以 $(D-2I)x=0$ 只可能有零解。这样得到
$$
\sigma_{\mathcal A}(D)=\{d_n:n\ge1\}\cup\{2\}.
$$
$d_n\ge1$，故 $D^{-1}=\operatorname{diag}(1/d_n)$。正平方根是 $\operatorname{diag}(\sqrt{d_n})$，由推论 5.5 知唯一。两条新对角列分别趋于 $1/2$ 与 $\sqrt2$，确实都在 $\mathcal A$ 中。

如果只保留 $d_n>2$ 的坐标，得到的投影是偶数坐标上取 $1$、奇数坐标上取 $0$ 的对角算子，不在 $\mathcal A$ 中。相应的指标函数在谱的极限点 $2$ 处不连续：命题 5.4 保证的是**连续**演算，不是任意按谱点取值的操作。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1**　设 $H=L^2([0,1])$，$M_x$ 为乘以坐标 $x$ 的算子。取含幺星子代数 $\mathcal P=\{p(M_x):p\in\mathbb C[t]\}$。证明 $I+M_x$ 在 $\mathcal B(H)$ 中可逆，但在 $\mathcal P$ 中不可逆。进一步用一个显式多项式序列证明 $\mathcal P$ 不在算子范数下闭。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2**　在 $\mathcal B(\mathbb C^2)$ 中取 $P=\operatorname{diag}(1,0)$。以 $P$ 为单位的子代数 $\mathcal C=P M_2(\mathbb C)P$ 是一维闭星代数。对 $\lambda\ne0$，分别求 $\lambda P$ 在 $\mathcal C$ 与 $M_2(\mathbb C)$ 中的谱。说明为何这不反驳定理 5.3。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3**　在例题 5.7 的 $\mathcal A$ 中考虑 $S=\operatorname{diag}(1/n)_{n\ge1}$。证明对任意非零 $x$ 都有 $\langle x,Sx\rangle>0$，但不存在 $\varepsilon>0$ 使 $S\ge\varepsilon I$。求其谱和正平方根，说明 $S$ 及其正平方根都是紧算子，且均没有有界逆。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4**　证明若 $P,Q\in\mathcal A$ 都为正且彼此交换，则 $PQ\ge0$；举两个不交换的正投影，使其乘积不是正算子。再证明：对自伴 $h$ 和实数 $c\ge0$，$-cI\le h\le cI$ 当且仅当 $\|h\|\le c$。可把 $c^2I-h^2$ 写成两个交换正算子的乘积。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5**　在命题 5.6 的假设下，若 $\rho$ 还是单射，证明它等距且其像为范数闭集。提示：先证明自伴 $h$ 的范数不变。若范数严格下降，可在 $\sigma_{\mathcal A}(h)$ 上找一个连续函数，在 $\sigma_{\mathcal B}(\rho(h))$ 上为零，但并非在前者上恒为零。

</div>
