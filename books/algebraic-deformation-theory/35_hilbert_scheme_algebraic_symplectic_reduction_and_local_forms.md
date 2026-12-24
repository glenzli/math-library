# 第三十五章　矩阵的迹二形式如何穿过两点相撞

第三十四章把有限点族放进一个带框矩阵空间，并把换基的自由度单独留了下来。现在在这个较大的空间上写一份常系数辛形式：一个矩阵方向与另一个矩阵方向配对，向量与余向量配对。施加交换子方程后，形式的退化方向恰好是换基方向；除掉这些方向，就能在原本没有「第一个点、第二个点」之分的 Hilbert 概形上得到辛形式。

## 35.1　共轭的微分与交换子的微分互为配对

在复向量空间 $V$ 上，令
$$
      W=\operatorname{End}V\oplus\operatorname{End}V\oplus V\oplus V^* .
$$
以 $(A,B,\xi,\eta)$ 为点，以 $(a,b,p,q)$ 为切方向。定义常系数二形式
$$
 \omega((a,b,p,q),(a',b',p',q'))
          =\operatorname{tr}(ab'-a'b)+q'(p)-q(p').
\tag{35.1}
$$
矩阵迹配对和向量对偶配对都非退化，所以 $\omega$ 非退化；常系数令它闭合。式 (34.5) 的换基作用保持它。记
$$
 \mu(A,B,\xi,\eta)=[A,B]+\xi\eta,\qquad
 \mathrm d\mu(a,b,p,q)=[a,B]+[A,b]+p\eta+\xi q .
$$
对 $Z\in\operatorname{End}V$，无穷小换基方向为
$$
             Z^\#=([Z,A],[Z,B],Z\xi,-\eta Z).
$$
迹的循环性将矩阵部分写成 $\operatorname{tr}(Z([a,B]+[A,b]))$，另两项恰补上 $\operatorname{tr}(Z(p\eta+\xi q))$。因此
$$
              \omega(Z^\#,\delta)=\operatorname{tr}\!\bigl(Z\,\mathrm d\mu(\delta)\bigr).
\tag{35.2}
$$
这就是这里的矩映射恒等式，也固定了符号；下文只用这条直接可算的等式，不调用一个未展开的约化公式。

## 35.2　约束满秩，剩下的退化恰是换基

取一个循环零解。若 $Z^\#=0$，则 $Z$ 与 $A,B$ 交换且 $Z\xi=0$，从而对一组循环向量生成的基全为零，所以 $Z=0$。若 $\mathrm d\mu$ 未满射，存在非零 $Z$ 使迹配对中它消去整个像；式 (35.2) 与 $\omega$ 的非退化性会迫使 $Z^\#=0$，矛盾。因此在循环零簇上，$n^2$ 个矩方程的微分满秩，Jacobian 判据给出光滑，维数是 $2n^2+2n-n^2=n^2+2n$。

设 $\mathcal G$ 是无穷小换基方向的空间。由式 (35.2)，零簇切空间为 $\mathcal G^\perp$，其中 $\perp$ 取关于 $\omega$ 的正交补。轨道留在零簇中，所以 $\mathcal G\subseteq\mathcal G^\perp$。因此受限二形式的根恰是
$$
    \mathcal G^\perp\cap(\mathcal G^\perp)^\perp
         =\mathcal G^\perp\cap\mathcal G=\mathcal G.
\tag{35.3}
$$
在框架丛的局部截面上拉回 $\omega$ 可得底上形式。换另一个截面相当于用随底点变化的 $g$ 左作用：切向量多出的项是换基方向，由上式配对为零，同一点处的固定 $g$ 又保持 $\omega$，所以两份拉回一致。外微分与拉回交换，故所得全局形式闭合；式 (35.3) 表明它在商的切空间上非退化。框架丛局部为底与 $\mathrm{GL}_n$ 的积，故底也光滑且维数减去 $n^2$。这样就同时得到 $\operatorname{Hilb}^n(\mathbb A^2)$ 光滑的另一份证明，以及其 $2n$ 维空间上的代数辛形式。此例是 [Nakajima 型箭图簇的平面点 Hilbert 概形](https://www-fourier.ujf-grenoble.fr/sites/ifmaquette.ujf-grenoble.fr/files/ginzburg_rev.pdf#page=28) 的秩一情形。

## 35.3　长度二的图上，辛形式不在判别式处失效

对 $n$ 个不同的带序点 $(x_j,y_j)$，用各点的幂等元作框。此时 $A,B$ 为以 $x_j,y_j$ 为对角元的对角矩阵，$\xi=(1,\ldots,1)$、$\eta=0$，故形式限制为 $\sum_j\mathrm dx_j\wedge\mathrm dy_j$。虽然此处给点编了号，和式在重新编号后不变。相撞时不能继续选这些幂等元，但可以选另一套和理想一起变化的框。

例如长度二且 $\{1,x\}$ 为基的图，用参数 $a,b,c,d$ 写
$$
      A=\begin{pmatrix}0&b\\1&a\end{pmatrix},\qquad B=cA+dI .
$$
向量是恒定的第一基向量，余向量为零，故沿这个截面 $\omega=\operatorname{tr}(\mathrm dA\wedge\mathrm dB)$。由于 $\operatorname{tr}(\mathrm dA\wedge\mathrm dA)=0$、$\operatorname{tr}(A)=a$、$\operatorname{tr}(A^2)=a^2+2b$，直接展开得
$$
       \omega=(a\,\mathrm da+\mathrm db)\wedge\mathrm dc
                        +\mathrm da\wedge\mathrm dd .
\tag{35.4}
$$
令 $P=b+a^2/2$，这就是 $\mathrm dP\wedge\mathrm dc+\mathrm da\wedge\mathrm dd$，在判别式 $a^2+4b=0$ 上也非退化。还可从独立点侧核对：若 $x_1,x_2$ 为两根，$y_j=cx_j+d$，两点二形式的和等于 $\tfrac12\mathrm d(x_1^2+x_2^2)\wedge\mathrm dc+\mathrm d(x_1+x_2)\wedge\mathrm dd$，与式 (35.4) 相合；而证明延伸的正是无判别式分母的矩阵图。

## 习题

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 对 $n=1$，直接验证式 (35.2) 的向量项符号，求循环零簇的商上的二形式。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 在 $I=(x^2,y)$ 处取 $\{1,x\}$ 框，写出零簇切向量限制。每个切向量用无穷小换基能否唯一归一到 $p=0,\ a(e_1)=0$？维数核对是多少？

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 在长度二的第一张图中，当 $c\ne0$ 时换到 $\{1,y\}$ 框。写出以 $y$ 为主坐标时的四个参数，并说明为何在该图中把主、次坐标调换后，计算原辛形式需改变符号。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 直接用式 (35.4) 求 $\omega^2/2$。由此在同一张图上检查二重根处的非退化性，而不换到两个独立点的坐标。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 设 $F=\operatorname{tr}A,G_0=\operatorname{tr}B$。约定 $\iota_{X_f}\omega=\mathrm df$、$\{f,g\}=\omega(X_f,X_g)$，求商上 $\{F,G_0\}$，并说明为何可在带框空间先算。

</div>

[本章习题解答](SOLUTIONS.md#第三十五章)
