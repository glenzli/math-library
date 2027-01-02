# 第十章　Radon–Nikodym 导数与 Lebesgue 分解

在区间 $[0,1]$ 上考虑长度测度与集中于点 $0$ 的原子测度之和。长度测度对自身具有常值密度；而点 $0$ 为长度零测集，任何非负密度在该点的积分均为零。如果参考测度在 $0$ 处也具有正原子质量，则相应原子测度可以由密度表示。

测度的密度表示取决于其与参考测度零集的关系。本章在 σ 有限条件下证明 Radon–Nikodym 定理，将一般测度分解为绝对连续部分与奇异部分；后者集中在某个参考零测集上。作为应用，构造给定子 $\sigma$ 代数时的条件期望。

## 10.1 绝对连续测度与奇异测度

设 $(X,\mathcal A)$ 为可测空间，$\mu$ 为其上的非负测度。若 $X$ 能由可数个 $\mu$ 测度有限的可测集覆盖，就称 $\mu$ 为 $\sigma$ 有限。

**定义 10.1（绝对连续和奇异）。** 设 $\mu,\nu$ 是 $(X,\mathcal A)$ 上的测度。若对每个 $A\in\mathcal A$，
$$
\mu(A)=0\quad\Longrightarrow\quad \nu(A)=0,
$$
则称 $\nu$ 对 $\mu$ **绝对连续**，记为 $\nu\ll\mu$。若存在 $N\in\mathcal A$ 使 $\mu(N)=0$ 且 $\nu(X\setminus N)=0$，则称 $\nu$ 与 $\mu$ **奇异**，记为 $\nu\perp\mu$。这里的集中集合只要求可测，不需要拓扑或闭性。

给定非负可测函数 $f$，记 $f\mu$ 为 $A\mapsto\int_A f\,\mathrm d\mu$：对每个 $A$，区域积分是指 $\int_X \mathbf1_A f\,\mathrm d\mu$，按本册的约定 $0\cdot\infty=0$。对不交的可测集，先把并的指示函数写成指示函数的有限部分和，再应用[第五章的单调收敛定理](05_monotone_convergence_and_additivity.md)，即可验证 $f\mu$ 是测度。因为零集上的非负积分为零，$f\mu\ll\mu$。

**命题 10.2（更换积分的参考测度）。** 设 $\nu=f\mu$，其中 $f$ 是非负可测函数。对每个非负可测函数 $h$，
$$
\int_X h\,\mathrm d\nu=\int_X h f\,\mathrm d\mu.
\tag{10.1}
$$

**证明。** 对 $h=\mathbf1_A$，这正是定义。对非负简单函数用有限加法和有限的非负倍数推广。最后选有限值非负简单函数 $h_n\uparrow h$，则 $h_n f\uparrow h f$，对两边用单调收敛即得。若 $f=\infty$，这个乘积极限仍成立：$h=0$ 时所有 $h_n$ 都为零，$h>0$ 时 $h_n$ 最终为正。

**引理 10.3（密度只在几乎处处意义下唯一）。** 若 $f\mu=g\mu=\eta$，其中 $f,g$ 非负可测，$\eta$ 是 $\sigma$ 有限测度，则 $f=g$ 在 $\mu$ 几乎处处成立。

**证明。** 取可测集 $B_n$ 覆盖 $X$，其中每个 $\eta(B_n)<\infty$。在每个 $B_n$ 上，$f,g$ 的积分均有限，故二者都在 $\mu$ 几乎处处有限。对固定 $n,k$，取
$$
A_{n,k}=B_n\cap\{f<\infty,\ g<\infty,\ f\ge g+1/k\}.
$$
两种写法都给出有限的 $\eta(A_{n,k})$。而 $f\ge g+1/k$ 给出 $\int_{A_{n,k}}f\,\mathrm d\mu\ge\int_{A_{n,k}}g\,\mathrm d\mu+\mu(A_{n,k})/k$，相同的两个有限积分迫使 $\mu(A_{n,k})=0$。令 $k$、$n$ 遍历正整数，便得到 $\{f>g\}$ 在除去已知例外集后为 $\mu$ 零集。交换 $f,g$，结论成立。

密度不必有点态导数的含义。对原子参考测度，密度在原子上的几乎处处常值决定对应质量；在一个参考零集上改变密度，却永远不会改变 $f\mu$。

## 10.2 有限测度的 Hahn 分割与 Lebesgue 分解

先考虑 $\mu(X)$、$\nu(X)$ 均有限的情形。对于非负密度 $f$，若 $f\mu\le\nu$，则定义两测度之差得到非负余测度。为判定余测度是否含有绝对连续部分，需确定某个可测集合及其所有可测子集上，两种测度之间的一致比例下界。

称 $\kappa:\mathcal A\to\mathbb R$ 为**有限有符号测度**，若 $\kappa(\varnothing)=0$，且对任意两两不交的可测集列 $(A_j)$，实数级数 $\sum_j\kappa(A_j)$ 收敛并等于 $\kappa(\bigcup_j A_j)$。两个有限非负测度的差满足此定义。Hahn 分割的证明从构造使 $\kappa$ 取得下确界的可测集入手。

**引理 10.4（Hahn 分割）。** 设 $\kappa$ 是 $(X,\mathcal A)$ 上的有限有符号测度，则 $\sup_{A\in\mathcal A}|\kappa(A)|<\infty$，且存在可测集 $P$，使 $\kappa(A)\ge0$ 对每个可测 $A\subseteq P$ 成立，且 $\kappa(A)\le0$ 对每个可测 $A\subseteq X\setminus P$ 成立。

**证明。** 对可测集 $B$，令 $M(B)$ 为所有可测子集 $A\subseteq B$ 的 $|\kappa(A)|$ 的上确界。若有 $M(B)=\infty$，则可选 $C\subseteq B$ 可测，满足 $|\kappa(C)|>|\kappa(B)|+1$。由 $\kappa(B\setminus C)=\kappa(B)-\kappa(C)$，两片的绝对质量都大于一。至少一片的 $M$ 仍为无穷，因为任一可测子集可沿这两片切分而得 $M(B)\le M(C)+M(B\setminus C)$。若 $M(X)=\infty$，从 $B=X$ 开始反复保留一片 $M$ 无穷的区域，再把每次未保留的那片记为 $A_j$。这些 $A_j$ 两两不交，且 $|\kappa(A_j)|>1$。可列可加性要求 $\sum_j\kappa(A_j)$ 收敛到有限值，其项绝对值却不趋于零。故 $M(X)<\infty$。

对递增可测集列，把其并写成第一项与相邻差集的不交并，可列可加性说明 $\kappa$ 从下连续。对 $B_n\downarrow B$，用它对 $B_1\setminus B_n$ 的从下连续，再从有限实数 $\kappa(B_1)$ 中相减，得到从上连续。

现在 $m=\inf_{A\in\mathcal A}\kappa(A)$ 是有限实数。选 $E_j\in\mathcal A$ 使 $m\le\kappa(E_j)<m+2^{-j}$。由有限可加性，
$$
\kappa(A\cap B)=\kappa(A)+\kappa(B)-\kappa(A\cup B)
\le\kappa(A)+\kappa(B)-m.
$$
因此对 $N\ge n$，归纳得 $\kappa(\bigcap_{j=n}^{N}E_j)\le m+\sum_{j=n}^{N}2^{-j}$。令 $B_n=\bigcap_{j\ge n}E_j$。用从上连续性得到
$$
m\le \kappa(B_n)\le m+\sum_{j\ge n}2^{-j}.
$$
$B_n$ 随 $n$ 增加，令 $B=\bigcup_n B_n$。由从下连续性得 $\kappa(B)=m$。若有可测 $A\subseteq B$ 使 $\kappa(A)>0$，那么 $\kappa(B\setminus A)=m-\kappa(A)<m$。若有可测 $A\subseteq X\setminus B$ 使 $\kappa(A)<0$，那么 $\kappa(B\cup A)=m+\kappa(A)<m$。两者皆矛盾，故 $P=X\setminus B$ 符合要求。证明中所有相减的量都是有限实数。

**定理 10.5（有限情形的密度与奇异余量）。** 若 $\mu,\nu$ 同在 $(X,\mathcal A)$ 上且均有限，则存在非负可测函数 $f$ 与有限非负测度 $\rho$，使得
$$
\nu=f\mu+\rho,\qquad \rho\perp\mu.
\tag{10.2}
$$

**证明。** 令 $\mathcal C$ 为所有满足 $\int_A g\,\mathrm d\mu\le\nu(A)$ 对每个 $A\in\mathcal A$ 成立的非负可测函数 $g$ 所成的集合。$0\in\mathcal C$。若 $g,h\in\mathcal C$，对每个 $A$ 把积分区域依 $\{g\ge h\}$ 和 $\{g<h\}$ 分开，就得到
$$
\int_A \max(g,h)\,\mathrm d\mu
\le \nu(A\cap\{g\ge h\})+\nu(A\cap\{g<h\})=\nu(A).
$$
所以 $\mathcal C$ 对取最大封闭。

记 $M=\sup_{g\in\mathcal C}\int_X g\,\mathrm d\mu\le\nu(X)<\infty$。选 $g_j\in\mathcal C$ 使 $\int_X g_j\,\mathrm d\mu>M-1/j$，并令 $f_n=\max(g_1,\ldots,g_n)$。则 $f_n\in\mathcal C$ 且 $f_n$ 递增到可测的 $f=\sup_n f_n$。对任意 $A$ 用单调收敛知 $\int_A f\,\mathrm d\mu\le\nu(A)$，所以 $f\in\mathcal C$。又因 $f\ge g_j$ 对所有 $j$ 成立，$\int_X f\,\mathrm d\mu=M$。

定义 $\rho(A)=\nu(A)-\int_A f\,\mathrm d\mu$。它有限且非负；对不交并的可加性可在两个有限测度的可列可加等式中相减，因此 $\rho$ 是测度。对每个正整数 $n$，把引理 10.4 用在 $\rho-(1/n)\mu$ 上，取得其非负一侧 $P_n$。对每个 $A$，有
$$
\tfrac1n\mu(A\cap P_n)\le\rho(A\cap P_n)\le\rho(A).
$$
于是 $f+\tfrac1n\mathbf1_{P_n}$ 仍属于 $\mathcal C$。若 $\mu(P_n)>0$，它在 $X$ 上的积分便严格大于 $M$，矛盾。因此 $\mu(P_n)=0$。令 $N=\bigcup_nP_n$，则 $\mu(N)=0$。$X\setminus N$ 包含于每个 $X\setminus P_n$，在这些集合的可测子集上 $\rho-(1/n)\mu$ 非正。因此
$$
0\le \rho(X\setminus N)\le\tfrac1n\mu(X\setminus N)\le\tfrac1n\mu(X)
\qquad(n\ge1).
$$
由 $\mu(X)<\infty$，右侧趋于零，得到 $\rho(X\setminus N)=0$，即 $\rho\perp\mu$。

## 10.3 σ 有限测度的 Lebesgue 分解与 Radon–Nikodym 定理

**定理 10.6（Lebesgue 分解）。** 设 $\mu,\nu$ 是同一可测空间 $(X,\mathcal A)$ 上的 $\sigma$ 有限测度。则存在分解 $\nu=\nu_{\mathrm{ac}}+\nu_{\mathrm{s}}$，满足 $\nu_{\mathrm{ac}}\ll\mu$、$\nu_{\mathrm{s}}\perp\mu$，而且 $\nu_{\mathrm{ac}}=f\mu$，其中 $f$ 非负可测且 $\mu$ 几乎处处有限。两个测度分量唯一，$f$ 在 $\mu$ 几乎处处意义下唯一。

**证明。** 取覆盖 $X$ 的可测集列 $(U_n)$、$(V_n)$，分别满足 $\mu(U_n)<\infty$、$\nu(V_n)<\infty$。令
$$
X_n=\left(\bigcup_{j\le n}U_j\right)\cap\left(\bigcup_{j\le n}V_j\right),\qquad X_0=\varnothing,\qquad
D_n=X_n\setminus X_{n-1}.
$$
$X_n$ 递增到 $X$，且两种测度在每个 $X_n$ 上都有限。所以 $(D_n)$ 是由两种测度都有限的两两不交可测集组成的划分。给 $D_n$ 配上迹 $\sigma$ 代数 $\mathcal A|_{D_n}=\{A\cap D_n:A\in\mathcal A\}$，对限制在该可测空间上的 $\mu|_{D_n},\nu|_{D_n}$ 应用定理 10.5，得到 $f_n$ 与奇异余量，并取 $N_n\subseteq D_n$，使 $\mu(N_n)=0$ 且余量集中在 $N_n$ 上。因为绝对连续部分在 $N_n$ 上为零，局部余量在每个可测 $A\subseteq D_n$ 上恰等于 $\nu(A\cap N_n)$。

令 $f(x)=f_n(x)$ 当 $x\in D_n$，并令 $N=\bigcup_n N_n$。每个局部函数的水平集属于迹 $\sigma$ 代数，且 $D_n\in\mathcal A$，故逐块作可数并可知 $f$ 在 $\mathcal A$ 上可测。每个 $f_n$ 在块上积分有限，$\mu$ 几乎处处有限；合并可数个零例外集即得全局的几乎处处有限。又有 $\mu(N)=0$。现在对任意 $A\in\mathcal A$，用 $\nu$ 的可列可加性和非负积分对不交并的可加性，得到
$$
\nu(A)
=\sum_n\left(\int_{A\cap D_n}f_n\,\mathrm d\mu+\nu(A\cap N_n)\right)
=\int_A f\,\mathrm d\mu+\nu(A\cap N).
$$
这建立了所求分解。即使两种测度在全空间上均为无穷，上式仍只涉及各分块的非负量求和，无需进行扩展实数的无穷相减。

为证唯一性，设有两个这样的分解，取两个奇异部分的集中零集的并 $N'$。它仍为 $\mu$ 零集。因此对任意 $A$，两个绝对连续部分在 $A\cap N'$ 上均为零，而两个奇异部分在 $A\setminus N'$ 上均为零。分别限制到这两处即知两种绝对连续部分都等于 $A\mapsto\nu(A\setminus N')$，两种奇异部分都等于 $A\mapsto\nu(A\cap N')$。这样比较不需要相减。由于 $\nu_{\mathrm{ac}}\le\nu$，$\nu_{\mathrm{ac}}$ 也 $\sigma$ 有限；引理 10.3 给出密度的 $\mu$ 几乎处处唯一性。证明不要求集中零集本身唯一。

**推论 10.7（Radon–Nikodym 定理）。** 若 $\mu,\nu$ 在同一可测空间上且均 $\sigma$ 有限，则 $\nu\ll\mu$ 当且仅当存在非负可测 $f$，使 $\nu(A)=\int_A f\,\mathrm d\mu$ 对每个可测 $A$ 成立。此函数 $f$ 在 $\mu$ 几乎处处意义下唯一，称为 $\nu$ 对 $\mu$ 的 **Radon–Nikodym 导数**，记作 $\mathrm d\nu/\mathrm d\mu$。

**证明。** 若 $\nu\ll\mu$，定理 10.6 的奇异部分集中在一个 $\mu$ 零集 $N$ 上，而 $\nu(N)=0$，故奇异部分为零。反之，积分在参考零集上为零，故有密度即绝对连续。唯一性由引理 10.3 得到。

Lebesgue 分解适用于一般参考测度，并不限于长度测度。绝对连续性与奇异性均相对于指定的 $\mu$ 而言。练习 10.4 说明条件 $\sigma$ 有限性在一般情形下不能省略。

## 10.4 Lebesgue 分解的例与条件期望

**例题 10.8（参考测度共有原子的密度）。** 在 $[0,1]$ 上用长度测度 $\lambda$，记 $\delta_t(A)=\mathbf1_A(t)$。求 $\nu=2t\,\lambda+3\delta_0+4\delta_1$ 对参考测度 $\mu=\lambda+2\delta_0$ 的分解。

**解。** 令 $f(t)=2t$ 当 $0<t<1$，且 $f(0)=3/2$、$f(1)=0$。对任意可测 $A$，
$$
\int_A f\,\mathrm d\mu
=\int_A 2t\,\mathrm d\lambda+2 f(0)\mathbf1_A(0)
=\int_A 2t\,\mathrm d\lambda+3\mathbf1_A(0).
$$
所以 $\nu=f\mu+4\delta_1$，其中 $4\delta_1$ 集中在 $\mu$ 零集 $\{1\}$ 上。由唯一性，这就是分解。$f(1)$ 的数值可以换，因为 $\mu(\{1\})=0$；$f(0)$ 的比值却不能换，$0$ 是 $\mu$ 的正质量原子。

**例题 10.9（奇异测度不必有单点质量）。** 令 $I=[0,1]$，在第九章的积 $\sigma$ 代数上，以 $\lambda\otimes\lambda$ 为参考，定义 $\xi(E)=\lambda(E_0)$，其中 $E_0=\{y:(0,y)\in E\}$。则 $\xi$ 是质量为 $1$ 的奇异测度，且每个单点的 $\xi$ 测度都为零。

**解。** 由[第九章命题 9.2](09_product_measure_null_sections.md)，每个 $E_0$ 都可测；不交并取截面后还是不交并，故 $\xi$ 为测度。它的总质量为 $\lambda(I)=1$，集中于 $\{0\}\times I$，后者的乘积测度为 $\lambda(\{0\})\lambda(I)=0$。任意单点的截面为空集或单点，都没有长度。因此该奇异测度没有非零单点质量，但集中于参考测度的零集。

**推论 10.10（对一个子 $\sigma$ 代数的条件期望）。** 设 $(\Omega,\mathcal F,\mathbb P)$ 是概率空间，$\mathcal G\subseteq\mathcal F$ 是子 $\sigma$ 代数，$Y$ 是 $\mathcal F$ 可测的实随机变量且 $\int_\Omega |Y|\,\mathrm d\mathbb P<\infty$。则存在 $\mathcal G$ 可测且可积的实随机变量 $Z$，使得
$$
\int_A Z\,\mathrm d\mathbb P=\int_A Y\,\mathrm d\mathbb P
\qquad(A\in\mathcal G).
\tag{10.3}
$$
满足条件的 $Z$ 在 $\mathbb P$ 几乎处处意义下唯一，记作 $\mathbb E[Y\mid\mathcal G]$。

**证明。** 在 $(\Omega,\mathcal G)$ 上取参考测度 $\mathbb P|_\mathcal G$。令 $\nu_+(A)=\int_A Y^+\,\mathrm d\mathbb P$、$\nu_-(A)=\int_A Y^-\,\mathrm d\mathbb P$，分别用 $Y^+=\max(Y,0)$ 与 $Y^-=\max(-Y,0)$ 构造两个有限非负测度。它们都对 $\mathbb P|_\mathcal G$ 绝对连续，因为 $\mathbb P$ 零集上的积分为零。推论 10.7 给出两个 $\mathcal G$ 可测的非负密度 $g_+,g_-$，它们的总积分分别等于 $\nu_+(\Omega),\nu_-(\Omega)$，均有限。对 $\mathcal G$ 可测的非负函数，用限制测度 $\mathbb P|_\mathcal G$ 积分与用原来的 $\mathbb P$ 相同：先核对 $\mathcal G$ 可测非负简单函数，再取单调极限；对实值可积函数，分别对正、负部应用该结论后相减。将它们在合并的 $\mathcal G$ 可测零例外集上置零，可令两者处处有限。于是 $Z=g_+-g_-$ 是 $\mathcal G$ 可测且可积的，两个积分表示相减得到 (10.3)。

若 $Z'$ 也满足条件，则 $\int_A(Z-Z')\,\mathrm d\mathbb P=0$ 对所有 $A\in\mathcal G$ 成立。分别取 $A=\{Z-Z'\ge 1/n\}$ 和 $A=\{Z'-Z\ge 1/n\}$，可知这些集合的概率都为零；取可数并得唯一性。

有限可测划分上的条件期望是式 (10.3) 的特例：在每个正概率分块上，条件期望的常值与该块概率的乘积等于相应积分。对于一般子 $\sigma$ 代数，不需要存在这样的有限或可列划分，条件期望由所有 $\mathcal G$ 中事件上的积分等式确定。

## 10.5 Jordan 分解、总变差与有符号测度密度

有符号测度在全集上的净值可能因正负部分抵消而为零。借助 Hahn 分割，可分别定义其正、负测度，并由有符号测度在各可测子集上的值计算这两个分量。

**定理 10.11（Jordan 分解与总变差）。** 设 $\kappa$ 是 $(X,\mathcal A)$ 上的有限有符号测度。存在唯一一对有限非负测度 $\kappa^+,\kappa^-$，使 $\kappa=\kappa^+-\kappa^-$ 且 $\kappa^+\perp\kappa^-$。对每个 $A\in\mathcal A$，有
$$
\kappa^+(A)=\sup_{D\in\mathcal A,\ D\subseteq A}\kappa(D),
\qquad
\kappa^-(A)=-\inf_{D\in\mathcal A,\ D\subseteq A}\kappa(D).
\tag{10.4}
$$
对 $A$ 的有限可测分割 $(A_j)$ 取 $\sum_j|\kappa(A_j)|$ 的上确界所得的**总变差** $|\kappa|(A)$，恰好等于 $\kappa^+(A)+\kappa^-(A)$。空集上的和取零。

**证明。** 按引理 10.4 取 $P$ 及其补 $N=X\setminus P$，令 $\kappa^+(A)=\kappa(A\cap P)$、$\kappa^-(A)=-\kappa(A\cap N)$。两个集合函数因分割两侧的符号条件非负，由 $\kappa$ 的可列可加性知是有限测度。它们分别集中在互不相交的 $P,N$ 上，且相减恰得 $\kappa$。

对每个可测 $D\subseteq A$，有 $\kappa(D)\le\kappa^+(A)$ 和 $-\kappa(D)\le\kappa^-(A)$。分别令 $D=A\cap P$ 和 $D=A\cap N$，对应的上界达到，给出 (10.4)。对任何另一个互相奇异的非负测度分解，在两部分各自集中之处也能得到这两个达到等号的集合，因此同样满足 (10.4) 且必相同。对任何有限分割，$|\kappa(A_j)|\le\kappa^+(A_j)+\kappa^-(A_j)$，加总给出总变差的上界。用 $A\cap P$ 与 $A\cap N$ 这两片就能达到上界。故总变差是两份有限测度之和，亦为有限测度。

**推论 10.12（有限有符号测度的 Radon–Nikodym 导数）。** 设 $\kappa$ 为有限有符号测度，$\mu$ 为同一可测空间上的 $\sigma$ 有限非负测度。称 $\kappa\ll\mu$，若每个 $\mu$ 零集 $A$ 都满足 $\kappa(A)=0$。此条件等价于存在实函数 $h\in L^1(\mu)$，使对所有可测 $A$ 有
$$
\kappa(A)=\int_A h\,\mathrm d\mu.
$$
这样的 $h$ 在 $\mu$ 几乎处处意义下唯一，且 $\kappa^+=h^+\mu$、$\kappa^-=h^-\mu$、$|\kappa|=|h|\mu$。

**证明。** 若 $\kappa\ll\mu$，任一 $\mu$ 零集的可测子集也都是 $\mu$ 零集，故 (10.4) 说明 $\kappa^+,\kappa^-\ll\mu$。推论 10.7 为这两个有限非负测度分别给出非负密度 $u,v$。两者的总积分有限，故 $\{u=+\infty\}\cup\{v=+\infty\}$ 是 $\mu$ 零集。在这个并集上将 $u,v$ 都置零后，$h=u-v$ 可测且 $\int|h|\,\mathrm d\mu\le\int(u+v)\,\mathrm d\mu<\infty$，表示式由相减得到。反过来，有表示式时，零集上的积分为零。

任一这样的 $h$ 的正负部在互不相交的 $\{h>0\}$ 和 $\{h<0\}$ 上给出两份互相奇异的有限正测度。由定理 10.11 的唯一性，它们分别等于 $\kappa^+$ 和 $\kappa^-$，相加即给出总变差的表示。由非负密度的唯一性，$h^+,h^-$ 均几乎处处唯一，所以 $h$ 也唯一。

例如在两点空间上，有符号测度在第一个点取值 $2$，给第二个点质量 $-2$。全集的净质量是零，Jordan 正部与负部的全空间质量都是 $2$，总变差为 $4$。若取只给第一个点正质量的参考测度，第二个点虽是参考零集，却仍有负质量，因此不存在相对它的密度。对可取正负值的密度，须检验的是每个参考零集上的净质量。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1（有限测度的绝对连续性与小集积分）。** 设 $\mu,\nu$ 都 $\sigma$ 有限且 $\nu\ll\mu$，并假设 $\nu(X)<\infty$。证明对每个 $\varepsilon>0$，存在 $\delta>0$ 使所有可测集 $A$ 都满足 $\mu(A)<\delta\Rightarrow\nu(A)<\varepsilon$。然后在 $\mu,\nu$ 仍均 $\sigma$ 有限但 $\nu(X)=\infty$ 的情形，给出这项一致控制失效的例子。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2（Radon–Nikodym 导数的链式法则）。** 设 $\mu,\nu,\eta$ 是同一可测空间上的 $\sigma$ 有限测度，并且 $\eta\ll\nu\ll\mu$。证明
$$
\frac{\mathrm d\eta}{\mathrm d\mu}
=\frac{\mathrm d\eta}{\mathrm d\nu}\frac{\mathrm d\nu}{\mathrm d\mu}
\quad \mu\text{ 几乎处处}.
$$
若还满足 $\mu\ll\nu$，证明 $\mathrm d\nu/\mathrm d\mu>0$ 在 $\mu$ 几乎处处成立，并能用倒数表示 $\mathrm d\mu/\mathrm d\nu$。说明为什么链式法则右边不受两个密度代表的选取影响。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3（积测度的 Lebesgue 分解）。** 设 $\mu,\nu$ 是 $X$ 上的有限测度，$\alpha,\beta$ 是 $Y$ 上的有限测度。已知 $\nu=f\mu+\nu_{\mathrm s}$、$\nu_{\mathrm s}\perp\mu$，以及 $\beta=g\alpha$。证明 $\nu\otimes\beta$ 对 $\mu\otimes\alpha$ 的绝对连续部分具有密度 $(x,y)\mapsto f(x)g(y)$，其奇异部分恰为 $\nu_{\mathrm s}\otimes\beta$。写出这份奇异质量集中在哪个乘积零集上。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4（σ 有限性不可省略的反例）。** 在 $[0,1]$ 的 Borel $\sigma$ 代数上取计数测度 $\mu$ 与长度测度 $\nu$。证明 $\nu\ll\mu$，但不存在非负可测函数 $f$ 使 $\nu=f\mu$，即使允许 $f$ 取无穷。指出和推论 10.7 的哪项条件不符。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5（条件期望的塔式性质）。** 设 $\mathcal G_1\subseteq\mathcal G_2\subseteq\mathcal F$ 为两个子 $\sigma$ 代数，$Y$ 是实的可积随机变量。用式 (10.3) 证明
$$
\mathbb E[\mathbb E[Y\mid\mathcal G_2]\mid\mathcal G_1]
=\mathbb E[Y\mid\mathcal G_1]
\quad\mathbb P\text{ 几乎处处}.
$$
再取 $[0,1]$ 上的长度概率测度，$Y(t)=t$，令 $\mathcal G_2$ 由左右两个半区间组成的分割生成，$\mathcal G_1=\{\varnothing,[0,1]\}$。算出这两个条件期望，并核对等式。

</div>

<div data-mb-exercise="ch10-ex06">

**练习 10.6（有符号测度的 Jordan 分解与密度）。** 在 $[0,1]$ 上令 $\kappa=(2t-1)\lambda+2\delta_0-3\delta_{1/2}$，其中第一项按 $A\mapsto\int_A(2t-1)\,\mathrm d\lambda$ 定义。写出 $\kappa^+$、$\kappa^-$，计算总变差的全空间质量。分别判断相对于 $\lambda$ 和相对于 $\mu=\lambda+\delta_0+2\delta_{1/2}$ 是否有密度。有密度时写出密度，并核对其 $L^1(\mu)$ 范数。

</div>

<div data-mb-exercise="ch10-ex07">

**练习 10.7（总质量收敛而总变差无界）。** 在正整数上令 $\kappa_n=\sum_{j=1}^n(-1)^{j+1}j^{-1}\delta_j$。证明 $\kappa_n(\mathbb N)$ 收敛而 $|\kappa_n|(\mathbb N)$ 无界。说明不存在定义在全体子集上的有限有符号测度 $\kappa$，使每个 $\kappa(\{j\})$ 都等于 $\lim_n\kappa_n(\{j\})$。

</div>
