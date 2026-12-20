# 第七章　积测度与 Tonelli 定理的有限矩形入口

在一张边长为 $1$ 的方纸上，沿对角线剪开，留下满足 $0<y<x<1$ 的部分。固定横坐标 $x$，这片纸的竖截面长为 $x$；固定纵坐标 $y$，横截面长为 $1-y$。把两种截面长度分别从 $0$ 积到 $1$，都得到面积 $1/2$。换一个切片方向，算的是同一块纸。

如果区域的边界不再由几条直线围成，事情就没有这么直接了。每个截面都能测量吗？即使能测量，所得长度随切片位置变化，是否构成一个可测函数？若纸面上还有一层厚薄不等的涂料，是否也能先算每条截面上的用量，再把它们积起来？矩形提供了一个起点：它的测度由两条边的测度相乘得到。困难在于，怎样把这条规则从矩形传到一般可测集，再传到非负函数。

## 7.1 矩形上的乘法

**定义 7.1（$\sigma$ 有限与积 $\sigma$ 代数）。** 测度空间 $(X,\mathcal A,\mu)$ 称为 **$\sigma$ 有限**的，如果存在可测集列 $(X_n)_{n\ge 1}$，使得 $X=\bigcup_{n\ge1}X_n$ 且对每个 $n$ 都有 $\mu(X_n)<\infty$。把 $X_n$ 换成前 $n$ 项的并，就可使这列集合递增。

给定可测空间 $(X,\mathcal A)$ 和 $(Y,\mathcal B)$，其**积 $\sigma$ 代数**是在 $X\times Y$ 上由全部可测矩形生成的 $\sigma$ 代数：
$$
\mathcal A\otimes\mathcal B
=\sigma\bigl(\{A\times B:A\in\mathcal A,\ B\in\mathcal B\}\bigr).
$$

**定理 7.2（积测度的存在唯一性）。** 若 $(X,\mathcal A,\mu)$ 和 $(Y,\mathcal B,\nu)$ 都是 $\sigma$ 有限的，则在 $(X\times Y,\mathcal A\otimes\mathcal B)$ 上存在唯一测度 $m$，使得对每个 $A\in\mathcal A$、$B\in\mathcal B$，
$$
m(A\times B)=\mu(A)\nu(B).
$$
乘法在 $[0,\infty]$ 中进行，约定 $0\cdot\infty=\infty\cdot0=0$。这样的 $m$ 称为**积测度**，记作 $\mu\otimes\nu$。完整证明见第 7.2 节：可先从截面积分构造测度，再验证唯一性。下文的积可测性始终指 $\mathcal A\otimes\mathcal B$，不指完备化后的 $\sigma$ 代数。

**定义 7.3（截面）。** 对 $E\subseteq X\times Y$，固定 $x\in X$ 或 $y\in Y$，分别记
$$
E_x=\{y\in Y:(x,y)\in E\},\qquad E^y=\{x\in X:(x,y)\in E\}.
$$
对函数 $f:X\times Y\to S$，记 $f_x:Y\to S$ 和 $f^y:X\to S$ 为相应的函数截面，即 $f_x(y)=f(x,y)=f^y(x)$。

下面反复用到前章的积分规则。第四章给出：对任意测度 $\rho$ 和可测集 $D$，$\int\mathbf1_D\,d\rho=\rho(D)$。第五章给出：同一测度空间上的非负可测函数，其有限和可以逐项积分，有限非负常数可以提出积分号；若非负可测函数 $h_n$ 逐点递增到 $h$，则 $h$ 可测且 $\int h_n\uparrow\int h$。这些规则都允许积分为无穷。

对可测集 $D$ 和常数 $a\in[0,\infty]$，有 $\int a\mathbf1_D\,d\rho=a\rho(D)$。有限 $a$ 的情形用第四、五章的上述规则；若 $a=\infty$，则对 $n\mathbf1_D\uparrow a\mathbf1_D$ 用单调收敛，包括 $\rho(D)=0$ 的情形。

**命题 7.4（有限个矩形的非负组合）。** 设两个因子测度空间均为 $\sigma$ 有限，$m=\mu\otimes\nu$。给定有限个可测矩形 $A_j\times B_j$ 和有限非负系数 $c_j$，令
$$
s=\sum_{j=1}^k c_j\mathbf1_{A_j\times B_j}.
$$
则 $s$ 积可测，所有截面 $s_x,s^y$ 都可测。函数 $U_s(x)=\int_Y s_x\,d\nu$ 和 $V_s(y)=\int_X s^y\,d\mu$ 分别在 $X,Y$ 上可测，且
$$
\int_{X\times Y}s\,dm
=\int_X U_s\,d\mu
=\int_Y V_s\,d\nu
=\sum_{j=1}^k c_j\mu(A_j)\nu(B_j).
$$

**证明。** 先取 $s=\mathbf1_{A\times B}$。固定 $x$ 时，$s_x$ 是 $\mathbf1_B$ 或零函数；固定 $y$ 时，$s^y$ 是 $\mathbf1_A$ 或零函数。因此两个内积分函数分别为 $\nu(B)\mathbf1_A$ 和 $\mu(A)\mathbf1_B$，都可测。

于是两个外积分都等于 $\mu(A)\nu(B)$，也就是定理 7.2 给出的矩形测度。对一般的 $s$，在积空间和各截面上用有限和与非负常数倍的规则，就得到所列等式；两个内积分函数也是非负可测函数的有限和。矩形无需两两不交。

## 7.2 先在有限矩形内推广

有限个矩形的并只有有限种竖截面：固定 $x$ 后，只须看哪些矩形的第一条边含 $x$。开头的三角形却有无穷多种竖截面。为了越过有限拼接，我们要用生成 $\sigma$ 代数的闭包性质。取补时可能遇到 $\infty-\infty$，所以先把运算限制在两条边测度都有限的矩形内。

**引理 7.5（$\pi$–$\lambda$ 定理）。** 设 $\mathcal P$ 是 $\Omega$ 的一族子集，对两两求交封闭。若 $\mathcal L$ 包含 $\Omega$ 和 $\mathcal P$ 中的每个集合，并对取补及可数个两两不交集的并封闭，则 $\sigma(\mathcal P)\subseteq\mathcal L$。

**证明。** 把具有题述三种性质（含 $\Omega$、对补封闭、对可数不交并封闭）的集合族称为 $\lambda$ 类。所有包含 $\mathcal P$ 的 $\lambda$ 类的交，仍是这样的类，记作 $\mathcal L_0$。它是最小的一个。任一 $\lambda$ 类也对嵌套集合的差封闭：若 $D\subseteq C$ 且二者都在类中，则 $C\setminus D=(C^c\cup D)^c$，括号内是不交并。

对 $D\in\mathcal L_0$，令 $\mathcal L_D=\{B\in\mathcal L_0:D\cap B\in\mathcal L_0\}$。它含 $\Omega$；取补时用 $D\cap B^c=D\setminus(D\cap B)$；取不交并时，交 $D$ 后所得集合仍两两不交。因此 $\mathcal L_D$ 是 $\lambda$ 类。若 $D\in\mathcal P$，由交封闭性，$\mathcal L_D$ 包含 $\mathcal P$，故等于 $\mathcal L_0$。交换交集两侧，这又说明对任意 $D\in\mathcal L_0$，$\mathcal L_D$ 都包含 $\mathcal P$，也就等于 $\mathcal L_0$。

所以 $\mathcal L_0$ 对交封闭，再由补得到对有限并封闭。任意可数并可改写成各项去掉此前各项后的不交并，故 $\mathcal L_0$ 是 $\sigma$ 代数。于是 $\sigma(\mathcal P)\subseteq\mathcal L_0\subseteq\mathcal L$。

**命题 7.6（集合的切片公式）。** 设 $(X,\mathcal A,\mu)$ 和 $(Y,\mathcal B,\nu)$ 都是 $\sigma$ 有限的，$m=\mu\otimes\nu$。对每个 $E\in\mathcal A\otimes\mathcal B$，所有 $E_x$ 都属于 $\mathcal B$，所有 $E^y$ 都属于 $\mathcal A$。函数 $u_E(x)=\nu(E_x)$ 和 $v_E(y)=\mu(E^y)$ 分别在 $X,Y$ 上可测，且
$$
m(E)=\int_X u_E\,d\mu=\int_Y v_E\,d\nu.
$$

**证明（同时给出定理 7.2 的证明）。** 先不使用积测度。固定可测矩形 $H=P\times Q$，其中 $\mu(P),\nu(Q)<\infty$。令 $\mathcal D_H$ 为使 $K=E\cap H$ 满足以下条件的积可测集 $E$ 所成的类：$K$ 的所有截面可测，$u_K,v_K$ 可测，两个外积分相等。若 $E$ 是矩形，$K$ 仍是矩形。按第 7.1 节的常数倍指示函数积分公式，直接对两个因子积分：对于 $K=A\times B$，$u_K=\nu(B)\mathbf1_A$、$v_K=\mu(A)\mathbf1_B$，两边外积分都等于 $\mu(A)\nu(B)$。所以 $\mathcal D_H$ 包含所有可测矩形，特别包含 $X\times Y$。

若 $E\in\mathcal D_H$，令 $K=E\cap H$、$L=E^c\cap H$。则 $L_x=H_x\setminus K_x$、$L^y=H^y\setminus K^y$，故各截面可测。各截面的测度有限，故 $u_L=u_H-u_K$、$v_L=v_H-v_K$，都是可测函数。对等式 $u_L+u_K=u_H$ 与 $v_L+v_K=v_H$ 积分，两个和都等于有限的 $\mu(P)\nu(Q)$，而 $\int_X u_K\,d\mu=\int_Y v_K\,d\nu$，所以 $u_L,v_L$ 的外积分也相等。

若 $E_j\in\mathcal D_H$ 两两不交，令 $K_j=E_j\cap H$、$K=\bigcup_jK_j$。每个 $K$ 的截面都是可测不交并。因此 $u_K=\sum_j u_{K_j}$，$v_K=\sum_j v_{K_j}$，二者可测；对非负部分和用第五章的单调收敛定理，两个外积分都是各项外积分之和，因而相等。由引理 7.5，$\mathcal D_H$ 就是整个积 $\sigma$ 代数。

现在取递增的有限测度覆盖 $P_n\uparrow X$、$Q_n\uparrow Y$，令 $E_n=E\cap(P_n\times Q_n)$。上面的结论适用于每个 $E_n$。因为 $E_n\uparrow E$，$E$ 的每个截面都是相应截面的递增并，因而可测。第一章的测度从下连续性给出 $u_{E_n}\uparrow u_E$、$v_{E_n}\uparrow v_E$，所以两个极限函数可测。再用单调收敛定理，得到外积分相等。

于是可以定义 $m(E)=\int_X u_E\,d\mu$。空集给出 $m(\varnothing)=0$；对两两不交的 $E_j$，测度 $\nu$ 的可列可加性给出 $u_{\bigcup_jE_j}=\sum_j u_{E_j}$，对这个非负和用单调收敛便得 $m(\bigcup_jE_j)=\sum_jm(E_j)$。所以 $m$ 是测度。在矩形 $A\times B$ 上，$u_{A\times B}=\nu(B)\mathbf1_A$；按第 7.1 节的常数倍指示函数积分公式，$m(A\times B)=\mu(A)\nu(B)$，包括零乘无穷的情形。

最后设 $\widetilde m$ 也在积 $\sigma$ 代数上满足矩形规则。对每个有限测度矩形 $H=P_n\times Q_n$，$E\mapsto m(E\cap H)$ 与 $E\mapsto\widetilde m(E\cap H)$ 是积 $\sigma$ 代数上的有限测度。它们在所有可测矩形上相等；由于总质量相同且有限，相等的集合类对补及可数不交并封闭。用引理 7.5 得它们对所有积可测集 $E$ 相等。令 $n\to\infty$，由从下连续性得到 $m(E)=\widetilde m(E)$。这给出了唯一的积测度，也完成了集合的切片公式。

## 7.3 从集合到 Tonelli 定理

截面可测，回答的是固定一条切线后能不能积分；内积分函数可测，回答的是移动切线后能不能再积一次。集合的切片公式同时处理了这两个问题。现在用简单函数把它们传给一般非负函数。

**定理 7.7（Tonelli 定理）。** 设 $(X,\mathcal A,\mu)$ 和 $(Y,\mathcal B,\nu)$ 都是 $\sigma$ 有限的，$m=\mu\otimes\nu$。若 $f:X\times Y\to[0,\infty]$ 是积可测函数，则对每个 $x\in X$，$f_x$ 是 $\mathcal B$ 可测的；对每个 $y\in Y$，$f^y$ 是 $\mathcal A$ 可测的。令
$$
U(x)=\int_Y f_x\,d\nu,\qquad V(y)=\int_X f^y\,d\mu.
$$
则 $U,V$ 分别在 $X,Y$ 上可测，并且
$$
\int_{X\times Y} f\,dm=\int_X U\,d\mu=\int_Y V\,d\nu.
$$
三项允许同时为 $\infty$。

**证明。** 对 $[0,\infty]$ 中任意 Borel 集 $C$，$f_x^{-1}(C)$ 是 $f^{-1}(C)$ 在 $x$ 处的截面，$(f^y)^{-1}(C)$ 是它在 $y$ 处的截面。命题 7.6 给出这两个原像的可测性。

若 $f$ 是有限值非负简单函数，写成有限个积可测集的指示函数的非负线性组合。对每一项用命题 7.6，再用第五章的非负积分运算，即得两个内积分函数的可测性和所求等式。

对一般的 $f$，令 $s_n=2^{-n}\lfloor 2^n\min(f,n)\rfloor$。截断、向下取整给出有限值可测简单函数。每次升高截断值并把网格加细，原先取到的网格点仍可取，所以 $s_n\le s_{n+1}$。在 $f$ 有限处，截断最终不起作用，取整误差小于 $2^{-n}$；在 $f=\infty$ 处，$s_n=n$。故 $s_n\uparrow f$。在每个截面上用第五章的单调收敛，得到 $s_n$ 的两个内积分函数分别递增到 $U$ 和 $V$，故二者可测。再对积空间和两个因子空间分别用单调收敛，即可把简单函数情形的等式取极限。

## 7.4 换序手算与有符号的边界

**例题 7.8（换一个方向积分）。** 在 $(0,1)$ 的 Borel 集上取 Lebesgue 长度测度，计算
$$
I=\int_0^1\left(\int_y^1 e^{x^2}\,dx\right)dy.
$$

**解。** 令 $D=\{(x,y):0<y<x<1\}$。它是矩形 $(r,1)\times(0,r)$ 对有理数 $r\in(0,1)$ 的并，因而积可测。$e^{x^2}$ 只依赖第一坐标，是可测函数，故 $e^{x^2}\mathbf1_D$ 非负积可测。两个因子都是有限测度空间，定理 7.7 允许换序。固定 $x$ 后，$y$ 的范围是 $(0,x)$，所以
$$
I=\int_0^1\left(\int_0^x e^{x^2}\,dy\right)dx
=\int_0^1 xe^{x^2}\,dx=\frac{e-1}{2}.
$$
最后一步用的是连续函数在闭有界区间上的长度积分与通常的 Riemann 积分相同。换序的好处是，先求截面的长度，恰好得到外积分需要的因子 $x$。

有符号的情形留给后续的 Fubini 定理。在同样的空间条件下，它将说明：若实值积可测函数 $g$ 满足 $\int |g|\,dm<\infty$，则两个方向的截面各自几乎处处绝对可积，两个逐次积分都等于积空间积分。内积分在例外零测集上可补定为零。仅仅算出两个有限的逐次积分，不能代替绝对可积条件。

**例题 7.9（逐行和逐列得到不同结果）。** 令 $X=Y=\{1,2,\ldots\}$，都带幂集 $\sigma$ 代数和计数测度。对
$$
g(i,j)=\mathbf1_{\{j=i\}}-\mathbf1_{\{j=i+1\}},
$$
计算两种逐次积分，并判断 $g$ 是否绝对可积。

**解。** 每个单点都是可测矩形，格点集可数，所以 $g$ 积可测。第 $i$ 行在第 $i$、$i+1$ 列分别取 $1,-1$，其余为零，行和为零。第 $1$ 列只有一个 $1$；每个 $j\ge2$ 的列在第 $j$、$j-1$ 行分别取 $1,-1$，列和为零。因此
$$
\sum_{i=1}^\infty\left(\sum_{j=1}^\infty g(i,j)\right)=0,\qquad
\sum_{j=1}^\infty\left(\sum_{i=1}^\infty g(i,j)\right)=1.
$$
可是 $|g|$ 的每行和都是 $2$，由定理 7.7，$\int |g|\,dm=\infty$。正部 $g^+=\max(g,0)$ 和负部 $g^-=\max(-g,0)$ 的每行和又都为 $1$，所以两者的积空间积分都是 $\infty$。有符号的积空间积分在这里没有定义，不能用 $\infty-\infty$ 给它赋值。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 令 $X=(0,2)$ 带 Borel 长度测度 $\ell$，$Y=\{1,2,\ldots\}$ 带幂集 $\sigma$ 代数和计数测度 $\#$。设
$$
s=2\mathbf1_{(0,3/2)\times\{1,2\}}+\mathbf1_{(1,2)\times\{2,3,4\}}.
$$
写出两个内积分函数，求 $s$ 的积空间积分。若把 $s$ 改为 $s+\mathbf1_{\{1\}\times Y}$，这两个函数和积空间积分各怎样变化？

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 在 $(0,1)$ 的 Borel 长度测度上，把
$$
\int_0^1\left(\int_{x^2}^{x}2y\,dy\right)dx
$$
改写为先对 $x$ 积分的逐次积分，并用两种顺序各算一次。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 设两个因子测度空间均为 $\sigma$ 有限，$E\in\mathcal A\otimes\mathcal B$。证明 $(\mu\otimes\nu)(E)=0$ 当且仅当 $\nu(E_x)=0$ 对 $\mu$ 几乎处处的 $x$ 成立。举例说明不能把“几乎处处”改为“每一处”。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 设 $(X,\mathcal A,\mu)$ 是 $\sigma$ 有限测度空间，$u:X\to[0,\infty]$ 可测。令 $T=(0,\infty)$ 带 Borel 长度测度。证明 $\{(x,t)\in X\times T:t<u(x)\}$ 积可测，并由切片公式推出
$$
\int_X u\,d\mu=\int_0^\infty \mu(\{x:u(x)>t\})\,dt.
$$
用此式计算 $(0,1)$ 上 $u(x)=x^{-1/2}$ 的长度积分。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 令 $X=Y=[0,1]$，都带 Borel $\sigma$ 代数。在 $X$ 上取计数测度 $\mu$，在 $Y$ 上取长度测度 $\nu$。证明对角线 $\Delta=\{(x,y):x=y\}$ 积可测，计算 $\mathbf1_\Delta$ 的两个逐次积分，并指出定理 7.7 的哪个条件不成立。

</div>
