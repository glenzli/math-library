# 第一百零九章　闭包、内部与映射：哪些包含能加强为等式

判断一个函数连续，通常检查每个开集的原像。不过在计算稠密集、边界和子集闭包时，更直接的方式是比较先取集合的闭包再映射与先映射再取闭包的结果。连续、开和闭映射各自提供不同方向的包含。本章系统建立这些判据，说明何时可以交换闭包或内部与原像运算，并应用它们来区分稠密集与无处稠密集在映射下的行为。

## 109.1 集合运算及闭包、内部的基本关系

对拓扑空间 $X$，记 $A\subseteq X$ 的闭包为 $\operatorname{cl}_X A$，内部为 $\operatorname{int}_X A$。由定义，闭包为包含 $A$ 的最小闭集，内部为包含于 $A$ 的最大开集，因此
$$
\operatorname{int}_X A\subseteq A\subseteq\operatorname{cl}_X A.
$$
二者都保序，且重复操作不再改变结果。例如若 $A\subseteq B$，则 $\operatorname{int}_X A\subseteq\operatorname{int}_X B$，因为左侧本身是包含于 $B$ 的开集。闭包的保序性同理。还有
$$
X\setminus\operatorname{cl}_X A=\operatorname{int}_X(X\setminus A),
\qquad
X\setminus\operatorname{int}_X A=\operatorname{cl}_X(X\setminus A),
$$
这是通过取补集将闭集的最小包含与开集的最大包含互换得到的。

给定函数 $f:X\to Y$（暂不要求连续），对 $A\subseteq X$ 定义像集 $f(A)\subseteq Y$；对 $B\subseteq Y$ 定义原像 $f^{-1}(B)\subseteq X$，这里的逆像不要求 $f$ 可逆。原像保持任意并、任意交及补集；像集保持任意并，却一般不保持交或补集。例如常值函数可将两个不交非空集合送为同一个单点，就是后两种保持关系可能失败的原因。下面始终用下标注明闭包与内部所属空间，以免混淆像与原像所在的拓扑。

## 109.2 连续性的两个闭包方向与内部判据

**定理 109.1（连续性的集合判据）。** 对函数 $f:X\to Y$，下列条件等价：

1. $f$ 连续；
2. 对每个 $A\subseteq X$，有 $f(\operatorname{cl}_X A)\subseteq\operatorname{cl}_Y f(A)$；
3. 对每个 $B\subseteq Y$，有 $\operatorname{cl}_X f^{-1}(B)\subseteq f^{-1}(\operatorname{cl}_Y B)$；
4. 对每个 $B\subseteq Y$，有 $f^{-1}(\operatorname{int}_Y B)\subseteq\operatorname{int}_X f^{-1}(B)$。

**证明。** 设 $f$ 连续。给 $x\in\operatorname{cl}_X A$，则 $f(x)$ 的任意开邻域的原像是 $x$ 的开邻域，必遇到 $A$，故目标邻域必遇到 $f(A)$。所以 $f(x)\in\operatorname{cl}_Y f(A)$，得第二项。反过来若第二项成立，对每个闭集 $C\subseteq Y$ 令 $A=f^{-1}(C)$。则
$$
f(\operatorname{cl}_X A)\subseteq\operatorname{cl}_Y f(A)\subseteq C.
$$
于是 $\operatorname{cl}_X A\subseteq A$，故 $A$ 闭，证明连续。这样第一、二项等价。

若第二项成立，给定 $B$，取 $A=f^{-1}(B)$。因 $f(A)\subseteq B$，第二项给
$$
f(\operatorname{cl}_X f^{-1}(B))\subseteq\operatorname{cl}_Y B,
$$
故第三项成立。反过来若第三项成立，对任意 $A$ 取 $B=f(A)$。由于 $A\subseteq f^{-1}f(A)$，闭包保序给
$$
\operatorname{cl}_X A\subseteq\operatorname{cl}_X f^{-1}(f(A))
\subseteq f^{-1}(\operatorname{cl}_Y f(A)).
$$
取像得第二项。最后在第三项中把 $B$ 替换为 $Y\setminus B$，对包含关系取补集并利用闭包与内部的互补关系及原像保持补集，恰得到第四项；反向相同。$\square$

例如包含映射 $f:(0,1)\hookrightarrow\mathbb R$ 连续，取整个定义域 $A=(0,1)$，左侧 $f(\operatorname{cl}_{(0,1)} A)=(0,1)$，右侧 $\operatorname{cl}_{\mathbb R}f(A)=[0,1]$。虽然有包含关系，却没有等式。这就是为什么需要明确闭包在哪个空间中计算。

## 109.3 开映射与原像闭包的另一个方向

称函数 $f:X\to Y$ 为开映射，如果任意 $X$ 中的开集其像都在 $Y$ 中开。这个性质本身不要求连续。

**定理 109.2（开映射的集合判据）。** 对函数 $f:X\to Y$，下列条件等价：

1. $f$ 是开映射；
2. 对每个 $A\subseteq X$，有 $f(\operatorname{int}_X A)\subseteq\operatorname{int}_Y f(A)$；
3. 对每个 $B\subseteq Y$，有 $f^{-1}(\operatorname{cl}_Y B)\subseteq\operatorname{cl}_X f^{-1}(B)$；
4. 对每个 $B\subseteq Y$，有 $\operatorname{int}_X f^{-1}(B)\subseteq f^{-1}(\operatorname{int}_Y B)$。

**证明。** 若 $f$ 开，$f(\operatorname{int}_X A)$ 本身在 $Y$ 中开且包含于 $f(A)$，故第二项成立。反过来若第二项成立，取任意开集 $A$，有 $f(A)=f(\operatorname{int}_X A)\subseteq\operatorname{int}_Y f(A)$，故 $f(A)$ 开。

设 $f$ 开，取 $x\in f^{-1}(\operatorname{cl}_Y B)$。对 $x$ 的每个开邻域 $U$，$f(U)$ 是包含 $f(x)$ 的开邻域，因而碰到 $B$；这意味着存在 $u\in U$ 满足 $f(u)\in B$，即 $U$ 与 $f^{-1}(B)$ 相交。故 $x\in\operatorname{cl}_X f^{-1}(B)$，第三项成立。第三项与第四项通过对 $Y\setminus B$ 取补集彼此等价。若第四项成立，对任意开集 $A\subseteq X$ 取 $B=f(A)$。由于 $A$ 开且包含于 $f^{-1}(B)$，故
$$
A\subseteq\operatorname{int}_X f^{-1}(B)
\subseteq f^{-1}(\operatorname{int}_Y B).
$$
取像得 $f(A)\subseteq\operatorname{int}_Y f(A)$，所以 $f(A)$ 开，证明第一项。$\square$

结合两个定理，得到三个重要结论：

- 若 $f$ 同时连续且开，则对所有 $B\subseteq Y$ 有
$$
f^{-1}(\operatorname{cl}_Y B)=\operatorname{cl}_X f^{-1}(B),\qquad
f^{-1}(\operatorname{int}_Y B)=\operatorname{int}_X f^{-1}(B).
$$
- 若上述闭包等式对所有 $B\subseteq Y$ 成立，则它的两个包含分别给出连续性与开性，故 $f$ 连续且开。
- 若仅上述内部等式对所有 $B$ 成立，同样推出连续且开。这里三个条件中的每一个都没有要求 $f$ 满射或单射。

一个连续但非开的反例是 $f:\mathbb R\to\mathbb R,\ f(x)=0$。取 $B=\mathbb R\setminus\{0\}$，则 $\operatorname{cl}_Y B=\mathbb R$，所以 $f^{-1}(\operatorname{cl}_Y B)=\mathbb R$；但 $f^{-1}(B)=\varnothing$，其闭包仍空。原像与闭包确实不能不加开性条件直接交换。

## 109.4 闭映射与像闭包的另一个方向

称函数 $f:X\to Y$ 为闭映射，如果每个 $X$ 中闭集的像都在 $Y$ 中闭。

**命题 109.3（闭映射的判据）。** $f$ 为闭映射当且仅当对每个 $A\subseteq X$，
$$
\operatorname{cl}_Y f(A)\subseteq f(\operatorname{cl}_X A).
$$
因此，$f$ 同时连续且闭当且仅当对所有 $A$ 有
$$
f(\operatorname{cl}_X A)=\operatorname{cl}_Y f(A).
$$

**证明。** 若 $f$ 闭，则 $f(\operatorname{cl}_X A)$ 是 $Y$ 中包含 $f(A)$ 的闭集，故含其闭包。反过来，若给出的包含成立，对闭集 $A$ 有 $\operatorname{cl}_X A=A$，所以 $\operatorname{cl}_Y f(A)\subseteq f(A)$，意味着 $f(A)$ 闭。最后用定理 109.1 的像闭包包含与本命题的包含合并即可。$\square$

注意开映射使原像与闭包在连续条件下交换，闭映射则使像与闭包在连续条件下交换。这两个交换公式作用于不同空间的任意子集，不应混淆。

## 109.5 稠密性与无处稠密性怎样传递

称 $D\subseteq X$ 稠密，如果 $\operatorname{cl}_X D=X$；称 $N\subseteq X$ 无处稠密，如果 $\operatorname{int}_X\operatorname{cl}_X N=\varnothing$。

**推论 109.4（稠密集的传递）。**

- 若 $f:X\to Y$ 连续且满射，$D\subseteq X$ 稠密，则 $f(D)$ 在 $Y$ 中稠密。
- 若 $f:X\to Y$ 连续且开，$E\subseteq Y$ 稠密，则 $f^{-1}(E)$ 在 $X$ 中稠密。
- 若 $f:X\to Y$ 连续且开，$N\subseteq Y$ 无处稠密，则 $f^{-1}(N)$ 在 $X$ 中无处稠密。

**证明。** 对第一条，由连续性 $Y=f(X)=f(\operatorname{cl}_X D)\subseteq\operatorname{cl}_Y f(D)$。对第二条，由闭包与原像交换，$\operatorname{cl}_X f^{-1}(E)=f^{-1}(\operatorname{cl}_Y E)=f^{-1}(Y)=X$。对第三条，两种交换公式给
$$
\operatorname{int}_X\operatorname{cl}_X f^{-1}(N)
=f^{-1}(\operatorname{int}_Y\operatorname{cl}_Y N)
=f^{-1}(\varnothing)=\varnothing.
$$
全部结论得到。$\square$

第三条不能无条件改成“无处稠密集的像无处稠密”。例如投影 $\pi:\mathbb R^2\to\mathbb R,\ \pi(x,y)=x$ 连续、开且满射，但水平直线 $\mathbb R\times\{0\}$ 在平面中闭且内部为空，因而无处稠密；其像却是整个实直线。这说明传递方向对于此类性质至关重要。

## 习题

<div data-mb-exercise="ch109-ex01">

**109.1** 设 $f:\mathbb R\to\mathbb R$ 恒为零。分别证明它连续、闭但不开，并给出一个 $B\subseteq\mathbb R$ 使原像闭包交换公式失败。

</div>

<div data-mb-exercise="ch109-ex02">

**109.2** 对包含映射 $i:(0,1)\hookrightarrow\mathbb R$，证明它连续且开，解释为什么它不闭，并分别写出对 $A=(0,1)$ 的两个像闭包表达式。

</div>

<div data-mb-exercise="ch109-ex03">

**109.3** 证明通常积拓扑中的投影 $\pi_X:X\times Y\to X$（$Y$ 非空）是连续、开、满射映射。写出任意 $B\subseteq X$ 的原像及其闭包公式，并说明对应结论为何没有要求 $Y$ 紧。

</div>

<div data-mb-exercise="ch109-ex04">

**109.4** 取 $\pi:\mathbb R^2\to\mathbb R,\ \pi(x,y)=x$，给出一个闭集 $A$ 使 $\pi(A)$ 不闭，并直接展示像闭包交换公式对 $A$ 的失败。

</div>

<div data-mb-exercise="ch109-ex05">

**109.5** 令 $\pi:\mathbb R^2\to\mathbb R$ 为第一投影。证明 $\pi^{-1}(\mathbb Q)$ 在平面中稠密、$\pi^{-1}(\{0\})$ 无处稠密，再说明一条水平直线的像可以不是无处稠密集。

</div>
