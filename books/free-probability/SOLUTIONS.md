# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 按矩阵乘法，若 $b=c$，则 $E_{ab}E_{cd}=E_{ad}$；若 $b\ne c$，则乘积为零。逐项相乘可知：只要有一个 $b_j\ne a_{j+1}$（$1\le j<m$），整个乘积就为零；若这些相等条件都满足，乘积就是 $E_{a_1b_m}$。最后这个矩阵只有在 $b_m=a_1$ 时才在对角线上有一个 $1$。因此，令 $a_{m+1}=a_1$，有
$$
\tau_n(E_{a_1b_1}\cdots E_{a_mb_m})
=
\begin{cases}
1/n,& b_j=a_{j+1}\quad(1\le j\le m),\\
0,&\text{其他情形}.
\end{cases}
$$
这也包含了 $m=1$ 时的对角线条件。

在给定的 $2\times2$ 例子中，$ABC=E_{11}$，$BCA=E_{22}$，而 $ACB=E_{11}E_{22}=0$。故三个矩分别是 $1/2,1/2,0$。前两个词互为循环移位，与命题 1.2 一致；第三个词改变了因子的循环次序。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** $T_\theta$ 是两个自伴矩阵的实线性组合，故自伴。例题 1.4 给出 $DS+SD=0$ 和 $D^2=S^2=I_2$，于是
$$
T_\theta^2=\bigl(\cos^2\theta+\sin^2\theta\bigr)I_2=I_2.
$$
又由迹的线性，$\tau_2(T_\theta)=0$。所以它同 $D$ 一样，偶次矩为一，奇次矩为零。

令 $J=DS$。由例题 1.4，$J^2=-I_2$、$\tau_2(J)=0$，且 $DT_\theta=(\cos\theta)I_2+(\sin\theta)J$。用 $J^2=-I_2$ 展开，再用三角加法公式，得
$$
\bigl((\cos u)I_2+(\sin u)J\bigr)
\bigl((\cos v)I_2+(\sin v)J\bigr)
=(\cos(u+v))I_2+(\sin(u+v))J.
$$
以此对 $m$ 归纳，再取迹，得到 $\tau_2((DT_\theta)^m)=\cos(m\theta)$。

由于 $D$ 和 $T_\theta$ 都平方为 $I_2$，任意两个多项式值可以分别写成 $\alpha I_2+\beta D$ 和 $\gamma I_2+\delta T_\theta$。它们的乘积期望减去各自期望的乘积，等于 $\beta\delta\cos\theta$。所以所有两段等式成立，当且仅当 $\cos\theta=0$；必要性只需取两个多项式都为 $t$。也就是 $\theta\in\pi/2+\pi\mathbb Z$。

若两者自由，定义 1.5 对两个中心化词 $DT_\theta$ 和 $DT_\theta DT_\theta$ 都要求期望为零。但 $\cos\theta=0$ 时，$\cos(2\theta)=2\cos^2\theta-1=-1$。故没有任何 $\theta$ 使它们自由。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 记 $\alpha_j=\varphi(a_j)$、$\beta_j=\varphi(b_j)$。把四个因子都写成中心化部分加标量倍的单位元，展开，并按保留的中心化因子数分组。

保留零个因子时，贡献为 $\alpha_1\alpha_2\beta_1\beta_2$。保留一个时，期望为零。保留两个且来自不同子代数时，由定义 1.5，期望也为零。保留两个且来自同一子代数时，有两项，分别为
$$
\beta_1\beta_2\varphi(a_1^\circ a_2^\circ),\qquad
\alpha_1\alpha_2\varphi(b_1^\circ b_2^\circ).
$$
保留三个时，若标签交替，则由定义 1.5 消失；若不交替，就合并相邻的两个同类因子。合并后是不同子代数中的两个因子，其中那个未参与合并的因子已中心化，因此命题 1.6 的两因子公式仍给出零。保留四个时，整个词中心化且交替，故期望为零。

最后，由线性和归一化，
$\varphi(a_1^\circ a_2^\circ)=\varphi(a_1a_2)-\alpha_1\alpha_2$，
$\varphi(b_1^\circ b_2^\circ)=\varphi(b_1b_2)-\beta_1\beta_2$。代入上述三项非必零的贡献，得
$$
\varphi(a_1b_1a_2b_2)
=\beta_1\beta_2\varphi(a_1a_2)
+\alpha_1\alpha_2\varphi(b_1b_2)
-\alpha_1\alpha_2\beta_1\beta_2.
$$

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 假设 $A,B$ 自由，令 $X=A-\tau_n(A)I_n$、$Y=B-\tau_n(B)I_n$。自伴矩阵的对角元为实数，所以 $\tau_n(A),\tau_n(B)$ 都是实数，$X,Y$ 仍自伴。它们也仍然可交换，因为只减去了标量矩阵。由定义 1.5，
$$
0=\tau_n(XYXY)=\tau_n(X^2Y^2).
$$
又因为 $X^2\in\mathbb C[A]$、$Y^2\in\mathbb C[B]$，命题 1.6 给出
$$
0=\tau_n(X^2)\tau_n(Y^2).
$$
由命题 1.2，$\tau_n(X^2)=\tau_n(X^*X)$ 为零当且仅当 $X=0$；对 $Y$ 也一样。因此至少一个中心化矩阵为零，原矩阵中至少一个是标量矩阵。

反过来，若其中一个是标量矩阵，它生成的子代数中唯一的中心化元素是零。对这两个子代数，长度至少为二的交替词必有一个因子来自标量一边，故乘积为零。长度为一的条件由中心化保证。于是定义 1.5 成立。这一方向并不需要额外假设 $AB=BA$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 记 $A,B$ 的对角元分别为实数 $a_i,b_i$。题设的交替词包含 $ABAB$，所以
$$
0=\tau_n(ABAB)=\frac1n\sum_{i=1}^n(a_i b_i)^2.
$$
各项非负，故每个 $a_ib_i$ 都为零。也就是说，两个矩阵的非零对角元必须出现在不相交的位置。由定义 1.5，若有一个矩阵为零，则它生成的标量子代数只能提供零作为中心化因子，这对矩阵便自由。因此在所求反例中，两个矩阵都非零。每个非零矩阵的对角元之和又为零，故各自至少有两个非零位置。位置不能重合，于是 $n\ge4$。

在 $n=4$ 时，取
$$
A=\operatorname{diag}(1,-1,0,0),\qquad
B=\operatorname{diag}(0,0,1,-1).
$$
两者都中心化，且 $AB=BA=0$。长度为一的词因中心化而有迹零；长度至少为二的交替词开头就是 $AB$ 或 $BA$，所以乘积为零。

但是 $\tau_4(A^2)=\tau_4(B^2)=1/2$，而 $A^2B^2=0$。取两个中心化因子 $A^2-\tfrac12 I_4$ 和 $B^2-\tfrac12 I_4$。展开得
$$
\tau_4\bigl((A^2-\tfrac12 I_4)(B^2-\tfrac12 I_4)\bigr)
=0-\tfrac14-\tfrac14+\tfrac14=-\tfrac14.
$$
这是来自两个生成子代数的合法交替词，却没有迹零，故两矩阵不自由。最小维数为 $4$。

</div>
