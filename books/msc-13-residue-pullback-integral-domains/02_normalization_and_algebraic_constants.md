# 第二章　整元素能把常数项补回多少

取 $R=\mathbb Q+t\mathbb Q(\sqrt2)[[t]]$，则 $\sqrt2$ 不在 $R$ 中，却在它的分式域内满足首一方程 $X^2-2=0$。如果把高次项的系数域换成 $\mathbb Q(u)$，其中 $u$ 对 $\mathbb Q$ 超越，常数级数 $u$ 同样可通过除以 $t$ 进入分式域，但它不满足任何以 $R$ 为系数的首一方程，因为这样的方程取常数项之后会让 $u$ 在 $\mathbb Q$ 上代数。这两种情况提示：把一个整环正规化，恢复的常数取决于域扩张的代数部分，而不是原来的幂级数乘法能容纳多少常数。

## 2.1　先限制负次项，再检查常数

沿用[上一章](01_pullback_domains_and_their_ideals.md)的 $k\subseteq K$、$V=K[[t]]$、$R=k+tV$ 及 $\mathfrak m=tV$。它们的公共分式域为 $K((t))$。对其中任意非零 Laurent 级数，$\operatorname{ord}$ 现在取整数值。称 $z\in K((t))$ 在 $R$ 上整，若存在 $n\ge1$ 和 $a_0,\ldots,a_{n-1}\in R$ 使
$$
z^n+a_{n-1}z^{n-1}+\cdots+a_0=0.
$$
整闭包是分式域内所有这样的元素所成的集合。若 $z\ne0$ 且 $\operatorname{ord}(z)<0$，等式左边的 $z^n$ 比任何其他非零项阶数都低：$\operatorname{ord}(a_i)\ge0$ 且 $i\operatorname{ord}(z)>n\operatorname{ord}(z)$。其最低系数不能抵消，所以这样的 $z$ 不可能整。由此可在整方程上合法地取常数项，无须给含负次项的 Laurent 级数定义剩余映射。

记 $k_{\mathrm{alg}}=\{c\in K:c\text{ 在 }k\text{ 上代数}\}$。它为 $K$ 的子域：若 $a,b$ 都在 $k$ 上代数，则 $k(a,b)$ 先后由两个有限维扩张得到，因而作为 $k$-向量空间有限维。其中每个元素的幂在有限维空间中线性相关，故仍在 $k$ 上代数；这同时处理和、积及非零元的逆。

**定理 2.1.** 对任意域扩张 $k\subseteq K$，$R=k+tK[[t]]$ 在其分式域 $K((t))$ 内的整闭包为
$$
\overline R=k_{\mathrm{alg}}+tK[[t]] .
$$
特别地，$R$ 整闭当且仅当 $k_{\mathrm{alg}}=k$；$\overline R=V$ 当且仅当 $K/k$ 是代数扩张。

**证明.** 若 $z$ 在 $R$ 上整，则上面的阶数比较给出 $z\in V$（零也在 $V$ 中）。取首一方程的常数项得到一个 $k[X]$ 中的首一方程，故 $\rho(z)\in k_{\mathrm{alg}}$。反过来，给定 $z\in V$ 且 $\rho(z)\in k_{\mathrm{alg}}$，选择一个首一 $q\in k[X]$ 使 $q(\rho(z))=0$。常数项映射是环同态，所以 $q(z)\in \mathfrak m\subset R$。多项式
$$
Q(X)=q(X)-q(z)
$$
的系数在 $R$ 内，最高次系数仍为 $1$，并且 $Q(z)=0$，于是 $z$ 整。最后比较两边的常数项域即得两个当且仅当。

关键是补偿项 $q(z)$ 虽未必等于零，却位于原环早已包含的 $tV$ 中；它只需要改动方程的常数系数。例如取 $z=\sqrt2+t(1+\sqrt2)$，$q(X)=X^2-2$。则
$$
q(z)=(4+2\sqrt2)t+(3+2\sqrt2)t^2\in R.
$$
因此 $z$ 满足 $X^2-2-q(z)=0$。常数项仍是 $\sqrt2$，所以 $z$ 不属于原环。

## 2.2　整闭包是否仍由有限个元生成

设 $S=\overline R$。即使每个新增常数都单独满足首一方程，也未必能用有限多个新增常数作为 $R$-模生成元。要区分两者，只需考察公共理想 $\mathfrak m$ 上方剩下什么。

**命题 2.2.** $S$ 是有限生成的 $R$-模，当且仅当 $[k_{\mathrm{alg}}:k]$ 有限。若此维数为 $d$，则最少需要 $d$ 个 $R$-模生成元。若 $S\ne R$，则
$$
(R:S)=\{s\in S:sS\subseteq R\}=\mathfrak m .
$$

**证明.** 因为 $S$ 与 $R$ 共用 $\mathfrak m$，把 $R$-模生成式取常数项，就把生成元的常数项变成 $k$-线性生成组，故有限性和生成元个数的下界成立。若维数为 $d$，选包含 $1$ 的一组 $k$-基 $c_1=1,c_2,\ldots,c_d$。任意 $s\in S$ 的常数项由这些基向量组合，减去该组合之后的尾项属于 $R$，由 $c_1$ 生成，故 $d$ 个元足够。对导理想，$\mathfrak m S\subseteq\mathfrak m$。若 $sS\subseteq R$，则 $s=s\cdot1\in R$。若 $s$ 的常数项为 $a\in k^\times$，取 $c\in k_{\mathrm{alg}}\setminus k$，则 $sc$ 的常数项 $ac$ 不在 $k$，矛盾。故 $s\in\mathfrak m$。

例如 $k=\mathbb Q$、$K=\mathbb Q(\sqrt2)(u)$，其中 $u$ 为不定元。此时 $k_{\mathrm{alg}}=\mathbb Q(\sqrt2)$。理由是：对任意域 $E$，$E(u)$ 中非常数的 $f=p(u)/q(u)$ 使 $u$ 满足 $p(X)-f q(X)=0$。该多项式在 $E(f)[X]$ 中非零，否则取 $q$ 的任一非零系数就会推出 $f\in E$。若 $f$ 在 $E$ 上代数，有限维扩张的传递性便会推出 $u$ 在 $E$ 上代数。因此在 $E(u)$ 中，只有 $E$ 的元素在 $E$ 上代数；取 $E=\mathbb Q(\sqrt2)$ 即得所述结论。于是 $S=\mathbb Q(\sqrt2)+tK[[t]]$，由 $1,\sqrt2$ 两个元最少生成，仍不含 $u$。正规化既不是整个 $V$，也没有把原来不在 $R$ 中的常数一概排除。

这个计算还区分了整闭和赋值环性质。取 $K=k(u)$ 时，$k_{\mathrm{alg}}=k$，所以 $R$ 整闭；但 $u$ 与 $u^{-1}$ 都不在 $R$，所以它不是赋值环。$1,u,u^2,\ldots$ 在 $k$ 上线性无关，由第一章知此例也不是 Noether 环。环的整闭性不蕴含这两种更强的性质。

## 习题

<div data-mb-exercise="ch02-ex01">

**2.1.** 令 $E=\mathbb Q(\sqrt5)$，$K=E(u)$，$u$ 为不定元，$k=\mathbb Q$。求 $R$ 的整闭包与该扩张的导理想，判定 $\sqrt5+t u$ 与 $u+t\sqrt5$ 各自是否在 $R$ 上整。

</div>

<div data-mb-exercise="ch02-ex02">

**2.2.** 设 $K/k$ 是无限维代数扩张。证明 $V$ 在 $R$ 上整却不是有限生成的 $R$-模，并说明 $R$ 非 Noether，$V$ 却是主理想整环。

</div>

<div data-mb-exercise="ch02-ex03">

**2.3.** 若 $z\in V$ 且其常数项 $c$ 在 $k$ 上代数，证明以 $z$ 为根的 $R[X]$ 首一多项式的最小次数等于 $[k(c):k]$。对 $k=\mathbb Q$、$K=\mathbb Q(\sqrt2)$、$z=\sqrt2+t^2$ 写出一个达到该下界的方程。

</div>

<div data-mb-exercise="ch02-ex04">

**2.4.** 对 $k\subseteq F\subseteq K$，设 $A_F=F+tV$。证明 $A_F/R$ 是整扩张当且仅当 $F/k$ 是代数扩张，而 $A_F$ 是有限生成的 $R$-模当且仅当 $[F:k]<\infty$。

</div>

<div data-mb-exercise="ch02-ex05">

**2.5.** 设 $K=k(u)$，$u$ 为不定元。证明 $R$ 中的理想 $(t)$ 与 $(ut)$ 分别等于各自常数层直线所决定的理想，并证明它们不可比较。从这个结论和定理 2.1 说明，整闭性并不蕴含所有理想按包含全序。

</div>
