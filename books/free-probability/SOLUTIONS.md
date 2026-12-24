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

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。**　由命题 2.5，位置 $1$ 的搭档只能是 $2,4,6,8$。代入 $c_0=c_1=1$、$c_2=2$ 和例 2.6 的 $c_3=5$，四类分别有
$$
c_0c_3=5,\qquad c_1c_2=2,\qquad c_2c_1=2,\qquad c_3c_0=5
$$
种，总数为 $14$。

不限交叉时，每次取尚未配对的最小位置，给它任选一个尚未配对的搭档。四次分别有 $7,5,3,1$ 种选择。每个配对都唯一确定这四次选择，所以总数为 $7\cdot5\cdot3\cdot1=105$，非交叉配对所占的比例是 $14/105=2/15$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。**　当 $\sigma>0$ 时，$u_k=\sigma^k m_k$。由命题 2.2，对每个整数 $n\ge 0$，
$$
u_{2n+1}=0,\qquad u_{2n}=\sigma^{2n}\frac{1}{n+1}\binom{2n}{n}.
$$
将定理 2.7 的递推两边乘上 $\sigma^{2n}$，并在右边每一项中写成 $\sigma^2\sigma^{2j}\sigma^{2(n-1-j)}$，可得
$$
u_{2n}=\sigma^2\sum_{j=0}^{n-1}u_{2j}u_{2(n-1-j)}
\qquad(n\ge 1).
$$

当 $\sigma=0$ 时，$\sigma X$ 恒为零，故 $u_0=1$，其余各阶矩全为零。递推仍成立：对每个 $n\ge 1$，左边为零，右边也因因子 $\sigma^2$ 为零。无论 $\sigma$ 是否为零，递推右边的矩的阶数都小于 $2n$，因此从 $u_0=1$ 开始逐项算下去，偶矩序列唯一确定。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。**　固定 $\{i,j\}$ 后，若一个点在 $i$ 与 $j$ 之间，另一个在这一段以外，两点成对就会与 $\{i,j\}$ 交叉：前者为 $u$、后者为 $v$ 时，端点次序是 $v<i<u<j$ 或 $i<u<j<v$。因此内部的 $j-i-1$ 个位置必须自行配完。若这个数是奇数，所求配对数为零。

若 $j-i-1=2r$，内部有 $2r$ 个位置，外部有 $2(n-1-r)$ 个。外部的一对可以同在一侧，也可以一左一右；在后一种情形，它的两个端点把整个区间 $[i,j]$ 夹在中间。两种情形都不会与 $\{i,j\}$ 或任何内部的对交叉。所以内部和外部可以分别取任意非交叉配对，再添上 $\{i,j\}$。按定义 2.4 的端点判据，保序重编号不改变非交叉性，所求数目为
$$
c_r c_{n-1-r}.
$$

对 $[8]$ 中的 $\{3,6\}$，有 $n=4$、$r=1$，故有 $c_1c_2=2$ 种。其中一种是
$$
\big\{\{1,8\},\{2,7\},\{3,6\},\{4,5\}\big\}.
$$
例如 $\{2,7\}$ 就连起了题目所说的两侧。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。**　定义 2.1 的密度在 $[-2,2]$ 外为零，而区间内 $x^{2n}\le 2^{2n}$，因此 $m_{2n}\le 2^{2n}$。

固定 $0<\varepsilon<2$，记 $a_\varepsilon=\mu([2-\varepsilon,2])$。密度在子区间 $[2-\varepsilon,2-\varepsilon/2]$ 上连续且严格为正，所以 $a_\varepsilon>0$。在 $[2-\varepsilon,2]$ 上有 $x^{2n}\ge(2-\varepsilon)^{2n}$。只取这段的贡献，就得到
$$
(2-\varepsilon)a_\varepsilon^{1/(2n)}
\le m_{2n}^{1/(2n)}\le 2
\qquad(n\ge 1).
$$
固定 $\varepsilon$ 后，$a_\varepsilon^{1/(2n)}$ 趋于 $1$，所以下极限至少是 $2-\varepsilon$，上极限至多是 $2$。再让 $\varepsilon$ 趋于零，两者都等于 $2$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。**　用定理 2.7 证明中的符号串对应。题设要求串的前 $r$ 位全是正号，剩下 $2n-r$ 位中还有 $n-r$ 个正号和 $n$ 个负号。不管前缀和时，这一段有 $\binom{2n-r}{n}$ 种排法，因为只需选择负号的位置。

若 $r=n$，剩下的全是负号，累加值从 $n$ 降到零，不会变负。这时公式给出 $1-0=1$，也包括空串的情形。

若 $r<n$，从零开始计算**剩余一段自身**的前缀和。全串不合格，当且仅当这个和曾达到 $-(r+1)$，因为在这一段开始前，全串已经累计了 $r$。在第一次达到 $-(r+1)$ 的位置停下，把这一段截至该位置的符号翻转。翻转的部分原先比正号多 $r+1$ 个负号，因此新的一段有 $(n-r)+(r+1)=n+1$ 个正号。

反过来，任意一个长 $2n-r$、有 $n+1$ 个正号的串，最终的和是 $r+2$，所以必有第一次达到 $r+1$ 的位置。在那里作同样的翻转，就得到一个第一次达到 $-(r+1)$ 的不合格段。翻转前的首次到达，恰好变成翻转后对相反数的首次到达，因此这两种操作互逆。不合格段有 $\binom{2n-r}{n+1}$ 个，从全部排法中减去它们即得所求。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 四段空档依次是 $\{2,3,4\}$、空集、$\{7,8\}$、空集。由命题 3.3 的空档分解，每段可以独立选取非交叉分拆，且放在一起后恰好得到所有符合要求的分拆。

三个位置不足以构成交叉，因而其分拆全都可用：单块有 $1$ 种，二元块加单点有 $3$ 种，三个单点有 $1$ 种。两个位置有 $2$ 种分拆，空档各只有 $1$ 种选择。总数为 $5\cdot1\cdot2\cdot1=10$。按定义 3.2，各段的权重和就是相应的矩，再乘上固定块的权重，得到
$$
\kappa_4 m_3m_0m_2m_0=\kappa_4m_3m_2.
$$

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 命题 3.4 给出
$$
\begin{aligned}
\kappa_1&=2,\\
\kappa_2&=7-2^2=3,\\
\kappa_3&=26-3\cdot2\cdot7+2\cdot2^3=0,\\
\kappa_4&=t-4\cdot2\cdot26-2\cdot7^2+10\cdot2^2\cdot7-5\cdot2^4=t-106.
\end{aligned}
$$
按命题 3.7，前四阶能与某个半圆分布相同，当且仅当第三、第四累积量均为零，且前两阶累积量就是半圆的中心和方差参数。这里 $\kappa_3$ 已为零，$\kappa_2=3>0$，所以恰在 $t=106$ 时匹配，唯一的参数是 $a=2$、$v=3$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 因为 $m_1=0$，命题 3.4 给出 $\kappa_1=0$、$\kappa_2=m_2$、$\kappa_3=m_3$。在命题 3.3 中取 $n=5$，按含位置 $1$ 的块的大小 $r$ 分情况：

- $r=1$ 时，因 $\kappa_1=0$，贡献为零。
- $r=2$ 时，两段的长度之和为 $3$。只有 $(0,3),(3,0)$ 不含长度 $1$，合计贡献 $2\kappa_2m_3$。
- $r=3$ 时，三段的长度之和为 $2$。只有把长度 $2$ 全放在一段才不出现 $m_1$，共有三种放法，合计贡献 $3\kappa_3m_2$。
- $r=4$ 时，四段的长度之和为 $1$，每项都含 $m_1$，贡献为零。
- $r=5$ 时，各段全空，贡献为 $\kappa_5$。

因此 $m_5=\kappa_5+2\kappa_2m_3+3\kappa_3m_2=\kappa_5+5m_2m_3$，即 $\kappa_5=m_5-5m_2m_3$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 令 $Y=X-a\,1$。由命题 3.7 证明中的中心矩公式，$a$ 为实数，$Y$ 自伴，且 $\varphi(Y)=0$、$\varphi(Y^2)=\kappa_2(X)=0$。对任意整数 $n\ge2$ 和任意实数 $s$，由正性，
$$
\begin{aligned}
0&\le \varphi\bigl((Y^{n-1}+sY)^*(Y^{n-1}+sY)\bigr)\\
 &=\varphi(Y^{2n-2})+2s\varphi(Y^n)+s^2\varphi(Y^2)\\
 &=\varphi(Y^{2n-2})+2s\varphi(Y^n).
\end{aligned}
$$
$Y^n$ 自伴，故其期望为实数。右边关于 $s$ 的一次式要在整个实数轴上非负，斜率必须为零，否则朝使一次项为负的方向取足够大的 $|s|$ 就会矛盾。因此 $\varphi(Y^n)=0$。连同 $\varphi(Y)=0$，展开 $(a\,1+Y)^n$ 后只剩常数项的期望，于是 $\varphi(X^n)=a^n$。

代数中的等式不一定成立。取 $\mathcal A=\mathbb C^2$，按坐标相乘，逐坐标取共轭作为 $*$，单位元是 $(1,1)$。令 $\varphi(z,w)=z$，则 $\varphi(1,1)=1$，且 $\varphi((z,w)^*(z,w))=|z|^2\ge0$。取 $X=(0,1)$，它自伴，每个正阶矩都为零，故命题 3.4 给出 $\kappa_2(X)=0$；但 $X\ne (0,0)=\varphi(X)\,1$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 先设 $\kappa_2(X)=v$，其余各阶累积量为零。在定义 3.2 的和式中，只需保留所有块都为二元块的分拆。奇数个位置不能全部配成对，所以奇阶矩为零。对 $r\ge1$，$2r$ 个位置的每个非交叉配对贡献 $v^r$，故 $m_{2r}=p_r v^r$，其中 $p_r$ 为 $[2r]$ 的非交叉配对数。这个计算在 $v=0$ 时仍成立，此时所有正阶矩为零。零阶矩按归一化为 $1$。

第 2.3 节的矩公式适用于中心为 $0$、半径归一为 $2$ 的半圆量 $S$：奇阶矩为零，偶阶矩为上述配对数。定义 3.6 中 $\sigma_{0,v}$ 是 $\sqrt v\,S$ 的分布；对 $v>0$，它的 $2r$ 阶矩正是 $p_r v^r$。对 $v=0$，它是原点的点质量，也给出同样的正阶矩和零阶矩。因此两边在每阶都匹配。

反过来，若 $X$ 在每阶的矩都与 $\sigma_{0,v}$ 匹配，由刚才的配对计算，取候选数列为第二项 $v$、其余各项为零，便满足 $X$ 在定义 3.2 中的每一道矩等式。命题 3.3 的唯一性说明，这个候选数列就是 $X$ 的自由累积量。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解**

先只中心化中间的因子：
$$
\varphi(UVW)=\varphi(V)\varphi(UW)+\varphi(UV^\circ W).
$$
再在最后一项中分别展开 $U=U^\circ+\varphi(U)1$ 和 $W=W^\circ+\varphi(W)1$。三因子项 $\varphi(U^\circ V^\circ W^\circ)$ 按定义 4.1 为零，因为来源是 $\mathcal U,\mathcal V,\mathcal U$，相邻来源不同。两个二因子项分别含 $\varphi(U^\circ V^\circ)$ 和 $\varphi(V^\circ W^\circ)$，也由定义 4.1 为零。最后一项含 $\varphi(V^\circ)=0$。因此 $\varphi(UV^\circ W)=0$，所求等式成立。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解**

记 $\alpha=\varphi(A^2)$、$\beta=\varphi(B^2)$。按每个词中 $A,B$ 的个数分类：

- 只有一种字母的两项贡献 $\varphi(A^4)+\varphi(B^4)$。
- 三个 $A$、一个 $B$ 的每项都形如 $A^jBA^{3-j}$，其中 $0\le j\le 3$。按练习 4.1 的恒等式，其期望为 $\varphi(A^3)\varphi(B)=0$；这里允许端点的因子是 $1$。三个 $B$、一个 $A$ 的四项同理。
- 两个 $A$、两个 $B$ 的六项中，$A^2B^2$、$B^2A^2$ 由命题 4.2 各贡献 $\alpha\beta$；$AB^2A$、$BA^2B$ 由练习 4.1 的恒等式各贡献 $\alpha\beta$。交替的 $ABAB$、$BABA$ 按定义 4.1 都贡献零。

所以
$$
\varphi((A+B)^4)=\varphi(A^4)+\varphi(B^4)+4\alpha\beta.
$$
经典情形可以按二项式展开。经典独立使 $\mathbb E[X^3Y]=\mathbb E[X^3]\mathbb E[Y]=0$，也使 $\mathbb E[XY^3]=0$。而 $\mathbb E[X^2Y^2]=\alpha\beta$，它的二项式系数为 $6$。因此
$$
\mathbb E[(X+Y)^4]=\varphi(A^4)+\varphi(B^4)+6\alpha\beta.
$$
两式相等当且仅当 $\alpha\beta=0$，也就是至少一个中心化变量的二阶矩为零。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解**

可在含 $C,D$ 的块对角 $*$-代数中算，每个块投影都保持单位、乘法和伴随；两个块期望以及它们的凸组合都是归一化正线性的。关于 $\psi_0$，任一中心化多项式交替词投影到左块，变成 $A,B$ 的中心化多项式交替词，故期望为零。关于 $\psi_1$，投影后是 $A+1,B+1$ 的中心化多项式交替词。加标量和减标量不会改变各自生成的含单位代数；仍可用 $A,B$ 的自由性，右块期望也为零。

例 4.7 给出 $\varphi(A)=\varphi(B)=0$，由命题 4.2 有 $\varphi(AB)=0$；右块的两个单变量期望均为 $1$，且 $\varphi((A+1)(B+1))=1$。因此
$$
\psi_\lambda(C)=\psi_\lambda(D)=\lambda,\qquad
\psi_\lambda(CD)=\lambda,
\qquad
\psi_\lambda(C^\circ D^\circ)=\lambda(1-\lambda),
$$
其中中心化按 $\psi_\lambda$ 完成。当 $0<\lambda<1$ 时，最后这个两因子期望不为零，故不自由。只有 $\lambda=0,1$ 是自由的端点。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解**

（1）设 $X,Y$ 自由。经典变量的乘法可交换，所以 $XYXY=X^2Y^2$。按命题 4.3，两种期望之差等于
$$
\mathbb E[(X-\mathbb E X)^2]\,
\mathbb E[(Y-\mathbb E Y)^2].
$$
故至少一个因子为零。例如，第一个因子为零时，对任意正整数 $m$，事件 $\{|X-\mathbb E X|\ge 1/m\}$ 的概率至多为 $m^2\mathbb E[(X-\mathbb E X)^2]=0$。取这些事件的并集，得到 $X=\mathbb E X$ 几乎处处成立。第二个因子为零时同理。

反过来，若 $X$ 几乎处处为常数，则 $X$ 的每个中心化多项式都几乎处处为零。定义 4.1 中，凡用到 $X$ 一侧的交替乘积，都含有这样的因子，因而期望为零；没用到这一侧的交替乘积只可能有一个因子，它已中心化。于是 $X,Y$ 自由。若 $Y$ 几乎处处为常数，证明相同。

（2）这个期望满足 $\varphi(1)=1$ 和 $\varphi(U^*U)=|U_{11}|^2\ge 0$。任一中心化的对角矩阵，其第一个对角元都为零。任取来自 $A$、$B$ 两侧的交替中心化因子，它们乘积的第一个对角元等于各因子第一个对角元的乘积，仍为零。由定义 4.1，$A,B$ 自由，虽然二者都不是标量矩阵。

这不与（1）冲突。把两个对角位置看成两个样本点，这个期望把全部概率给了第一个点。两个变量在这个概率下都几乎处处为常数；在第二个点上的不同取值不影响期望，却使矩阵本身不等于标量矩阵。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解**

两条下标规则仍各是自身的逆，所以 $C,D$ 是自伴的置换矩阵，且 $C^2=D^2=1$。归一化迹是归一化的正线性期望：$\tau(1)=1$，而 $\operatorname{Tr}(U^*U)$ 是 $U$ 的所有矩阵元的模平方之和。

置换矩阵的迹是固定基向量的个数，因为恰好在这些位置上对角元为 $1$。$C,D$ 的固定点分别要满足 $2n\equiv 1$、$2n\equiv-1\pmod N$。由于 $N$ 是偶数，这两个同余式均无解，所以 $\tau(C)=\tau(D)=0$。再由 $C^2=D^2=1$，两侧的中心化多项式仍分别是 $C$ 和 $D$ 的倍数。

现在只需计算交替词的迹。$CD$ 使下标加 $2$，$DC$ 使下标减 $2$，所以：

- 偶数长度 $r=2k$ 的词是 $(CD)^k$ 或 $(DC)^k$，作用分别为 $n\mapsto n+r$ 和 $n\mapsto n-r$。当 $0<r<N$ 时，两种平移都没有固定点。
- 奇数长度 $r=2k+1$ 的词是 $(CD)^k C$ 或 $(DC)^k D$，作用分别为 $n\mapsto r-n$ 和 $n\mapsto-r-n$。固定点要满足 $2n\equiv r$ 或 $2n\equiv-r\pmod N$。右边是奇数，模数是偶数，不可能有解。

因此长度小于 $N$ 的交替词全都取迹为零，乘上中心化因子的标量系数后仍为零。但长度为 $N$ 的词 $(CD)^{N/2}$ 使下标加 $N$，所以它就是 $1$，归一化迹为 $1$。这违反定义 4.1。给定任何有限的检验长度上限，只要选一个更大的偶数 $N$，就得到一对通过这些检验但并不自由的算子。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 记 $T=(t_{jk})$。单位矩阵满足 $\varphi(I_2)=1$，而
$$
\varphi(T^*T)=(T^*T)_{11}=|t_{11}|^2+|t_{21}|^2\ge 0,
$$
所以 $\varphi$ 归一化且正。按定义 5.1，$T^\circ=T-t_{11}I_2$ 的第一列是 $(0,t_{21})^{\mathsf T}$，于是
$$
\operatorname{Var}_\varphi(T)=|t_{21}|^2.
$$
零方差矩阵恰好是所有上三角矩阵，不只是标量矩阵。特别地，$X=E_{12}$ 的方差为 $0$，而 $X^*=E_{21}$ 的方差为 $1$。在这个泛函下，定义里的 $(X^\circ)^*X^\circ$ 不能任意换成 $X^\circ(X^\circ)^*$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** $U,V$ 都中心化。由命题 5.3，不同来源的 $\varphi(X_j^*X_k)$ 为零，所以展开 $\varphi(U^*V)$ 时，只剩共同来源 $X_2$ 的一项：
$$
\varphi(U^*V)=(1-i)v_2.
$$
同一命题给出
$$
\operatorname{Var}_\varphi(U)=v_1+2v_2,\qquad
\operatorname{Var}_\varphi(V)=v_2+4v_3.
$$
因为 $U+V=X_1+(2+i)X_2-2X_3$，故 $\operatorname{Var}_\varphi(U+V)=v_1+5v_2+4v_3$，所求差为 $2v_2$。

若 $v_2>0$，则 $\varphi(U^*V)\ne 0$。$U^*$ 和 $V$ 分别是两个生成子代数中的中心化元素，所以这个非零的长度二矩违反了定义 5.2，$U,V$ 不自由。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 坐标平均把单位 $(1,1,1)$ 送到 $1$，并把 $T^*T$ 送到三个坐标模平方的平均，因而归一化且正。直接计算得
$$
\varphi(X)=\varphi(Y)=0,\qquad
\varphi(XY)=\varphi(YX)=0,\qquad
\varphi(X^2)=\frac23,\qquad \varphi(Y^2)=2.
$$
由于 $X,Y$ 自伴，按定义 5.1 展开中心化和的平方长度，交叉项为零，结果是 $\frac23|\alpha|^2+2|\beta|^2$，即题中的方差等式。

但是 $X^2-\varphi(X^2)1=\frac13Y$ 属于 $X$ 生成的子代数，并且中心化；$Y$ 则是 $Y$ 生成的子代数中的中心化元素。它们的乘积期望为 $\frac13\varphi(Y^2)=\frac23$。定义 5.2 要求检验生成子代数中的所有中心化元素，不只检验 $X$ 和 $Y$ 本身，因此这两个元素并不自由。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 先拆中间因子，再在第一处来源内合并 $P,R$：
$$
M=P Q^\circ R+\varphi(Q)(PR)^\circ+\varphi(Q)\varphi(PR)1.
$$
第一项的来源依次为 $1,3,1$，三个因子都中心化，故按定义 5.2 期望为零。第二项也中心化，所以
$$
\varphi(M)=\varphi(Q)\varphi(PR),\qquad
M^\circ=P Q^\circ R+\varphi(Q)(PR)^\circ.
$$

现在用上面的三项展开替换 $M$，用其伴随展开替换 $M^*$。由定义 5.1 后的伴随性质，字取伴随后仍中心化交替：顺序反转，各因子仍在原来的子代数中且仍中心化。提出两侧的标量系数后，每项都是在 $Y$ 两侧各接一个来源只在 $\{1,3\}$ 中的中心化交替字，或者某一侧不接字。$Y$ 始终保留在中间，来源为 $2$，所以凡是有接缝的地方，来源都不同。每项都是非空中心化交替字，由定义 5.2 期望为零。求和便得 $\varphi(M^*YM)=0$。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 若整个族自由，对每个 $k$ 取两组指标 $\{1,\ldots,k-1\}$ 和 $\{k\}$。它们不相交，由命题 5.8，生成的 $\mathcal B_{k-1}$ 和 $\mathcal A_k$ 自由。

反过来，假设每一对 $\mathcal B_{k-1},\mathcal A_k$ 都自由。对 $n$ 归纳。$n=1$ 时，定义 5.2 中只有长度一的检验，由中心化条件即得。设 $n\ge 2$，则前 $n-1$ 个子代数满足同样的逐次加入条件，由归纳假设构成自由族。

取整个族中的任一非空中心化交替字。若来源 $n$ 没有出现，直接用前 $n-1$ 个子代数的自由性。若来源 $n$ 出现，把每一段连续来自前 $n-1$ 个子代数的非空字合成一个因子。每段按原来源看仍是中心化交替字，所以由归纳假设其期望为零；合成的因子属于 $\mathcal B_{n-1}$。原字中两个来源 $n$ 的因子不能相邻，故合并后，留下的是 $\mathcal B_{n-1}$ 与 $\mathcal A_n$ 中的中心化因子交替组成的字。首尾若没有旧来源的段，就不添因子。两代数的自由性使这个字的期望为零。这样就验证了整个族的定义 5.2。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 三个正整数块大小之和为 $5$，只有 $3+1+1$ 和 $2+2+1$ 两种情形。第一种只须选出三元块，有 $\binom{5}{3}=10$ 种。其余两块都是单点，按第三章定义 3.1 不可能参与交叉。

第二种先选单点，有 $5$ 种选法。把余下四个位置按从小到大记为 $a<b<c<d$。三种配对中，只有 $\{a,c\}\mid\{b,d\}$ 交叉，所以每次选完单点都有两种合格配对，共 $5\cdot2=10$ 种。两类相加得 $20$。按式 (6.2)，这也是 $P_5(\lambda)$ 中 $\lambda^3$ 的系数。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 以下简记 $P_j=P_j(\lambda)$。在式 (6.4) 中取 $z^5$ 的系数，因 $P_0=1$，得到
$$
\begin{aligned}
P_5
&=(\lambda-1)P_4+\sum_{i=0}^4 P_i P_{4-i}\\
&=(\lambda+1)P_4+2P_1P_3+P_2^2.
\end{aligned}
$$
代入命题 6.5 的前四阶矩：
$$
\begin{aligned}
P_5(\lambda)
={}&(\lambda+1)(\lambda+6\lambda^2+6\lambda^3+\lambda^4)\\
&+2\lambda(\lambda+3\lambda^2+\lambda^3)+(\lambda+\lambda^2)^2\\
={}&\lambda+10\lambda^2+20\lambda^3+10\lambda^4+\lambda^5.
\end{aligned}
$$
其中 $\lambda^3$ 的系数为 $20$，与练习 6.1 的三块计数一致。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 设共同的累积量为 $\lambda$。按命题 6.5，$P_2(\lambda)=\lambda+\lambda^2=12$，所以 $(\lambda-3)(\lambda+4)=0$。定义 6.4 对这两个参数都给出形式矩序列，且 $P_1(\lambda)=\lambda$，故第一矩的两个候选是 $3$ 和 $-4$。

若要求概率测度实现，命题 6.8 排除 $-4$，也保证 $3$ 确实可以实现。此时第四矩为
$$
P_4(3)=3+6\cdot9+6\cdot27+81=300.
$$

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 由命题 6.3 的逐阶换算，第 $j$ 阶自由累积量只由 $m_1,\ldots,m_j$ 决定。前四个矩没有改动，所以前四个自由累积量仍与参数 $1$ 的常数累积量序列相同，都是 $1$。由命题 6.5，$m_1=1$、$m_2=2$，因而 $m_2-m_1^2=1>0$。

取 $q(x)=x^3-x$。若有实现这些矩的概率测度，由 $m_4=P_4(1)=14$ 可得
$$
\int q(x)^2\,d\mu(x)=m_6-2m_4+m_2=1-28+2=-25.
$$
平方的积分不能为负，因此不存在这样的测度。通过均值和方差的检验，不等于通过所有多项式平方的检验。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** $\lambda=0$ 的唯一性已在命题 6.8 中证明。设 $\lambda>0$，令 $\mu$ 为命题 6.8 给出的、集中在 $[0,R]$ 的实现，令 $\nu$ 为任意另一个实现。对每个正整数 $n$ 和每个 $\varepsilon>0$，
$$
(R+\varepsilon)^{2n}\nu(\{|x|\ge R+\varepsilon\})
\le \int x^{2n}\,d\nu(x)=P_{2n}(\lambda)
=\int x^{2n}\,d\mu(x)\le R^{2n}.
$$
除以 $(R+\varepsilon)^{2n}$ 并令 $n$ 趋于无穷，得到 $\nu(\{|x|\ge R+\varepsilon\})=0$。取 $\varepsilon=1/k$ 并取并集，得到 $\nu$ 也集中在 $[-R,R]$。

两者的矩相同，故所有实多项式的积分相同。用到标准的 Weierstrass 逼近定理：紧区间上的每个实连续函数都能由实多项式一致逼近。因为两份测度的总质量都是 $1$，一致逼近的误差也控制积分误差，所以它们对 $[-R,R]$ 上的每个连续函数积分相同。

最后，对任意实数 $t$，用连续函数近似半直线 $(-\infty,t]$ 的指示函数：在 $x\le t$ 时取 $1$，从 $t$ 到 $t+1/k$ 线性减到 $0$，此后取 $0$。这些函数都在 $0$ 与 $1$ 之间，并逐点趋于该指示函数。由有界收敛，两份测度在每条这样的半直线上取值相同。于是它们在每个半开区间 $(a,b]$ 上也取值相同，从而在这些区间生成的 Borel 集上相同，即 $\nu=\mu$。

</div>


## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 记 $m(a,b)=\varphi(ab)$，类似地记 $m(a,b,c)=\varphi(abc)$。两点只有一个两点块或两个单点块，故
$$
\kappa_2(a,b)=m(a,b)-\varphi(a)\varphi(b).
$$
三点的分拆都非交叉：除了单块和全为单点，还有三个“两点加单点”的分拆。将它们的权重减去，再用二阶公式，得
$$
\kappa_3(a,b,c)=m(a,b,c)-m(a,b)\varphi(c)-m(a,c)\varphi(b)
               -m(b,c)\varphi(a)+2\varphi(a)\varphi(b)\varphi(c).
$$
所有子词均按原顺序取矩。例中的 $a,b$ 都中心化；$ab=E_{11}$、$ba=E_{22}$。所以 $\kappa_2(a,b)=1$ 而 $\kappa_2(b,a)=0$。即使只到二阶，也不能默认累积量在任意状态下是对称的。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 由二阶公式，$\kappa_2(ab,cd)=\varphi(abcd)-\varphi(ab)\varphi(cd)$。矩展开中，$\varphi(ab)\varphi(cd)$ 贡献的恰是每一块都完全落在 $\{1,2\}$ 或 $\{3,4\}$ 内的四个分拆，因为每一侧各有同块与分开两种。剩下的非交叉分拆按块大小分类如下：

- 单块：唯一一个，贡献 $\kappa_4(a,b,c,d)$。
- 三点块与单点：任选一个单点，四种都跨过分界，贡献 $\sum_{k=1}^4\kappa_3(x_{\hat k})\varphi(x_k)$，其中 $x=(a,b,c,d)$、$x_{\hat k}$ 表示按原顺序删去第 $k$ 项。
- 两个两点块：$(12)(34)$ 已减去，$(13)(24)$ 交叉而本来就不在矩展开中；只留 $(14)(23)$，贡献 $\kappa_2(a,d)\kappa_2(b,c)$。
- 一个两点块与两个单点：两点块需跨过分界，可从前两个位置和后两个位置各选一个，恰四种。每个权重是这一对的二阶累积量乘另两点的期望。
- 四个单点：已经减去。

因此共有 $1+4+1+4=10$ 项，而且没有把交叉配对当作主项或减项。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 由定理 7.6，只需考虑单色非交叉分拆；单点权重又由中心化为零。因此两个 $A$ 必须合成一对。对 $AB^2AB^2$，第一个和第二个 $A$ 围住两个 $B$，另两个 $B$ 在外边。一个 $B$ 块若同时跨越这个内外分界，就与 $A$ 对交叉。所以两组各必须形成一个二元块，给出
$$
\varphi(AB^2AB^2)=\kappa_2(A)\kappa_2(B)^2=\varphi(A^2)\varphi(B^2)^2.
$$
对 $AB^4A$，四个 $B$ 都在两个 $A$ 之间，它们可以取任意一个非交叉分拆。所有这些权重之和便是 $\varphi(B^4)$，所以 $\varphi(AB^4A)=\varphi(A^2)\varphi(B^4)$。后者减前者的差为
$$
\varphi(A^2)\big(\varphi(B^4)-\varphi(B^2)^2\big)
=\varphi(A^2)\varphi((B^2-\varphi(B^2)1)^2)\ge0.
$$
由正性，两因子都非负，故差为零恰当至少有一个因子为零。这里为零的是一个平方的期望，若不假设态忠实，不能把它直接改成算子为零。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 两个模型都满足各自的两个字母平方为单位。因此任意词可反复消去相邻的同类字母，得到空词或交替词。如果原词长度至多五，约化后也至多五。在空词情形，两边的矩都为一；在非空交替情形，第四章例 4.7、4.8 的下标公式给出末下标 $\pm r$，其中 $1\le r\le5$。它在直线和模 $6$ 的环上都不是零，所以两边的矩都为零。这证明所有短词的矩相同。

式（7.1）的逐阶反解只用到当前词和较短的子词。因此这两对里，任意长度不超过五的累积量都相同。对长度六的交替词，第四章给出环上的 $\psi((CD)^3)=1$，而直线上 $\varphi((AB)^3)=0$。比较两个六阶矩展开：所有真分拆只用到至多五阶的累积量，所以它们逐项相等。又直线那一对自由，故 $\kappa_6(A,B,A,B,A,B)=0$；于是 $\kappa_6(C,D,C,D,C,D)=1$。这指出了一个低阶检验全通过、六阶才失败的情形。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 一阶结论显然。假定低于 $n$ 阶的累积量均循环不变。圆周上的循环移动保持非交叉性，因为两个块交叉恰好意味着存在沿圆周交替出现的四个端点，这个条件不依赖从哪里开始读。故循环移动给出 $\mathrm{NC}(n)$ 上的双射。

对任何真分拆，各块大小都小于 $n$。把首位置移到词末时，每块所用的输入顺序或者完全没变，或者仅将自己的第一个参数移到最后；归纳假设保证每一块权重不变。因此循环移动前后，所有真分拆的权重和相同。总矩也相同，因为迹性质可把整个余下的词作为一块。因此从式（7.1）中减去真分拆的和，单块项 $\kappa_n$ 也相同。证明没有使用任意换序，不能从循环不变性推出任意置换不变性。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 可将 $X$ 视为 $L^2(\mu)$ 上乘以坐标的算子，并以常数 $1$ 给出向量态。则 $aI+bX$ 的谱分布恰是所说的推前测度。由多线性与命题 7.2 的单位消失性质，一阶累积量为 $a+b\kappa_1(X)$，而 $n\ge2$ 阶累积量为 $b^n\kappa_n(X)$。所以
$$
R_\nu(w)=a+b\sum_{n\ge1}\kappa_n(X)(bw)^{n-1}=a+b R_\mu(bw).
$$
当 $b=0$ 时，$aI+bX=aI$ 的分布是 $\delta_a$，$R$ 变换恒为 $a$。因此 $R_{\mu\boxplus\delta_a}=R_\mu+a$，它正是 $b=1$ 时的仿射推前公式。由矩的唯一性，$\mu\boxplus\delta_a$ 是 $x\mapsto x+a$ 对 $\mu$ 的平移。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 直接积分得 $G_\beta(\zeta)=\tfrac12(\zeta-1)^{-1}+\tfrac12(\zeta+1)^{-1}=\zeta/(\zeta^2-1)$。若 $w=G_\beta(\zeta)$，则 $w\zeta^2-\zeta-w=0$。要使反函数在 $w=0$ 附近满足 $\zeta\sim1/w$，只能取
$$
K_\beta(w)=\frac{1+\sqrt{1+4w^2}}{2w},
\qquad
R_\beta(w)=\frac{\sqrt{1+4w^2}-1}{2w},
$$
其中平方根在零处取 $1$。自由加法给出 $K_{\beta\boxplus\beta}(w)=1/w+2R_\beta(w)=\sqrt{1+4w^2}/w$。反求 $w$ 时，$w^2=1/(\zeta^2-4)$，再用 $w\sim1/\zeta$ 选定无穷远处的分支，得
$$
G_{\beta\boxplus\beta}(\zeta)=\frac1\zeta(1-4/\zeta^2)^{-1/2}
=\frac1\zeta\sum_{k\ge0}\binom{2k}{k}\zeta^{-2k}.
$$
最后一个展开使用二项式级数。因此卷积的奇阶矩为零，$2k$ 阶矩为 $\binom{2k}{k}$。而 $2\cos\Theta=e^{\mathrm i\Theta}+e^{-\mathrm i\Theta}$，展开其幂后，只有总指数为零的项在均匀相位下留下；奇阶没有可保留的项，$2k$ 阶恰有 $\binom{2k}{k}$ 项。两个测度都紧支撑且矩相同，故相同。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 由推论 7.7，
$$
\kappa_n(S_N)=N^{1-n/2}\kappa_n(X_1).
$$
一阶为零，二阶恒为 $v$；三阶以上逐阶趋零。对中心化量，第三矩就是第三累积量，第四矩是第四累积量加两个非交叉配对的贡献。因此
$$
\varphi(S_N^3)=N^{-1/2}\kappa_3(X_1),\qquad
\varphi(S_N^4)=2v^2+N^{-1}\kappa_4(X_1).
$$
对任意固定阶，式（7.1）是有限个累积量乘积之和，故可在每项内取 $N\to\infty$。极限只有二元块可能有非零权重，奇阶为零，偶数 $2k$ 阶等于 $v^k$ 乘非交叉配对数。由第二章的半圆矩公式，这就是 $\sigma_{0,v}$；如果 $v=0$，正阶极限都为零，即零点质量的矩。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 在每个 $\mu_i$ 的紧支撑区间上，连续函数在 $L^2(\mu_i)$ 中稠密：由测度正则性，可用紧集与开集从内外逼近一个可测集，在它们之间取值从 $1$ 连续降到 $0$，以此先逼近示性函数，再逼近简单函数。多项式在该区间的连续函数中一致稠密，所以也在 $L^2(\mu_i)$ 中稠密。将逼近多项式各自减去其在 $\mu_i$ 下的均值，就是把它们正交投影到 $H_i^\circ$；因此中心化多项式向量 $p(M_x)\Omega_i$ 在 $H_i^\circ$ 中稠密。

给定一个允许的标签词 $i_1,\ldots,i_n$ 和各空间的中心化多项式向量 $h_j=p_j(M_x)\Omega_{i_j}$，定理 8.3 的从右至左的计算给出
$$
p_1(X_{i_1})\cdots p_n(X_{i_n})\Omega=h_1\otimes\cdots\otimes h_n.
$$
按各因子逼近，再利用简单张量对各因子的连续性，便可逼近任何同标签词的简单张量；这些张量的线性组合在对应张量积空间稠密。再对长度和标签做有限直和逼近，同时保留空词 $\Omega$，就得到整个 $\mathcal F$。故 $\Omega$ 对共同生成的代数循环。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 若这样的 $\nu$ 存在，用例题 8.5 和 $R$ 变换的加法得到
$$
R_\nu(w)=(b-a)+(v-u)w.
$$
一次项系数是方差，所以必须有 $v-u\ge0$。当 $v\ge u$ 时，取 $\nu=\sigma_{b-a,v-u}$，其 $R$ 正好等于上式；例题 8.5 又保证卷积为所求的 $\sigma_{b,v}$。$v=u$ 时这个答案是 $\delta_{b-a}$，仍然成立。

一般地，紧支撑情形若已知 $\mu$ 与 $\mu\boxplus\nu$，形式恒等式给出 $R_\nu=R_{\mu\boxplus\nu}-R_\mu$。命题 8.1 从 $R$ 唯一确定所有矩，而紧支撑概率测度由各阶矩唯一确定。因此存在时至多有一个答案；方差不合格的情况也说明，形式相减不会自动保证存在。

</div>


## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 由定义，$G_\mu(z)=1/(4z)+3/(4(z-2))$。按 (9.2)，对 $[0,2]$ 两处原子都在端点，故极限为 $(1/4+3/4)/2=1/2$；对 $[0,1]$ 只有 $0$ 处原子在左端点，极限是 $(1/4)/2=1/8$。在 $c=2$ 取点质量极限，只有 $3/(4(z-2))$ 贡献 $3/4$，另一个分式在 $2$ 附近解析有界，乘 $\eta$ 后消失。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 反函数关系是 $z=1/G+sG$，所以 $sG^2-zG+1=0$。分支 $G=(z-\sqrt{z^2-4s})/(2s)$ 按 $\sqrt{z^2-4s}\sim z$ 取，在 $\mathbb H$ 可用 $\sqrt{z-2\sqrt s}\sqrt{z+2\sqrt s}$ 实现。根在 $(-2\sqrt s,2\sqrt s)$ 从上面趋于 $i\sqrt{4s-x^2}$，在区间外为实，因此由反演得到密度 $\sqrt{4s-x^2}/(2\pi s)$，区间外为零。$G$ 在端点附近有界，点质量公式给零。密度在区间内部严格正，所以支撑是整个闭区间。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 当 $\lambda=1$ 时，密度是 $\sqrt{4-x}/(2\pi\sqrt{x})$，没有原子。近零 $\sqrt{4-x}=2+O(x)$，积分得到
$$
\mathrm{FP}_1([0,\varepsilon])
=\frac{2}{\pi}\sqrt{\varepsilon}+O(\varepsilon^{3/2}).
$$
当 $0<\lambda<1$ 且 $\varepsilon<\ell_\lambda$，整个区间只有位于 $0$ 的点质量，所以概率恒为 $1-\lambda$。前者虽然密度无界，其小区间质量仍趋零；后者并不趋零。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 由 (9.5)，$\lambda>1$ 时支撑与零隔开，$G$ 在零点解析，且 $G(0)=-\int x^{-1}\,d\mathrm{FP}_\lambda(x)$。令 $z\to0$，(9.3) 给 $(\lambda-1)G(0)+1=0$，故所求积分为 $1/(\lambda-1)$。当 $\lambda=1$，正谱延伸到零，密度近零为 $\pi^{-1}x^{-1/2}$，因此乘以 $x^{-1}$ 后积分发散；$G$ 在零点不有限，不能把它当成可直接代入的数。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 写 $G=z^{-1}+m_1z^{-2}+m_2z^{-3}+O(z^{-4})$。在 $zG^2-(z+1-\lambda)G+1$ 中，$z^{-1}$ 系数为 $\lambda-m_1$，$z^{-2}$ 系数为 $(1+\lambda)m_1-m_2$。因此 $m_1=\lambda$、$m_2=\lambda+\lambda^2$、方差为 $\lambda$。第六章的第一块递推 $M=1+\lambda uM/(1-uM)$ 在 $u$ 和 $u^2$ 的系数上分别给 $m_1=\lambda$ 和 $m_2=\lambda(m_1+1)$，两边一致。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解答。** 由例 10.3 或固定点，$m(z)=((z-2)-\sqrt{(z-2)^2-16})/8$，其中平方根与 $z-2$ 在无穷远同阶。支撑端点是 $2\pm 2\sqrt4$，即 $-2,6$。由第九章半圆反演公式，中心密度是 $\sqrt{16}/(8\pi)=1/(2\pi)$，正好等于 $1/(\pi\sqrt t)$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解答。** $R$ 变换加上 $tw$，表示原一阶与三阶累积量不变，二阶累积量增 $t$。前三阶的矩分别为 $\kappa_1$、$\kappa_2+\kappa_1^2$、$\kappa_3+3\kappa_1\kappa_2+\kappa_1^3$，因为三个位置只有一块、一个双点块加单点、全单点这三种块型。代入变化得到前三个矩 $b_1,b_2+t,b_3+3b_1t$，故方差为 $b_2-b_1^2+t$。这个加法作用于中心后的二阶量，不意味着第三个原点矩不变。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解答。** 对 $m=G_\mu(z-tm)$ 求导得 $m'=G_\mu'(\omega)(1-tm')$。由积分求导，$|G_\mu'(\omega)|\le\int|\omega-x|^{-2}\,d\mu(x)$；根据定理 10.1 的证明，右边是 $v/(\eta+tv)$，其中 $v=-\Im m>0$。故 $t|G_\mu'(\omega)|<1$，允许解出所给分式。$\eta=0$ 时这个严格不等号可能丢失；例如两点输入在 $t=a^2$、$\omega=0$ 的局部映射中，$1+tG_\mu'(0)=0$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解答。** $a^2=1$ 是临界方差。$t=1/2$ 有谱隙，具体由 $F'(0)=1-t=1/2>0$ 保证零点实解析局部逆；$t=1$ 由 $\eta=y^3/(1+y^2)$ 得 $v\sim\eta^{1/3}$，零点没有开谱隙；$t=2$ 时 $y\to1$，$v\to1/2$，而局部逆导数非退化，故连续密度在零点为 $1/(2\pi)$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解答。** 证明中的 $v\le(\eta+tv)^{-1}$ 等价于 $tv^2+\eta v-1\le0$。取正根给出细化的上界。等号要求 $|\omega-x|=\eta+tv$ 对 $\mu$ 几乎处处成立，也就是 $x=\Re\omega$ 几乎处处。因此 $\mu$ 必是这个点的点质量；这时 $m=(\omega-x)^{-1}$ 纯虚，故 $\Re\omega=\Re z$。反之，若 $\mu=\delta_{\Re z}$，例 10.3 给平移半圆，由关于 $\Re z$ 的对称，$m(z)$ 纯虚，于是积分核每处取到上述等号。故条件充分必要。

</div>

## 第十一章　两个自由量相乘，谁能与另一种颜色同桌

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解。** 为简写，用 $12|3$ 表示 $\{1,2\}$、$\{3\}$ 两块。对 $\gamma=(123)$ 逐一用 $\beta=\alpha^{-1}\gamma$ 得
$$
K(1|2|3)=123,\quad K(123)=1|2|3,\quad
K(12|3)=1|23,\quad K(13|2)=12|3,\quad K(1|23)=13|2.
$$
例取 $12|3$，弦 $(1,2)$ 把 $\bar1$ 单独围在一侧，$\bar2,\bar3$ 在另一侧，因此正得 $K=1|23$。这也说明用的是先作用 $\gamma$ 再作用 $\alpha^{-1}$ 的右补公式。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解。** 对 $n=1$ 只有一块，$\kappa_1(ab)=f_1g_1$；对 $n=2$，单块和全拆分互补，$\kappa_2(ab)=f_2 g_1^2+f_1^2g_2$。对 $n=3$，单块与三个单点互补；其它三种各有一对与一个单点，其补也同型，所以
$$
\kappa_3(ab)=f_3g_1^3+f_1^3g_3+3f_2f_1g_2g_1.
$$
三项都由联合分拆给出，不是 $f_3g_3$；黑和白同时各为完整三块的画会交叉。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解。** 直接看 $(ab)^n$，因子是中心化的 $a,b$ 交错词，按自由性定义，期望为零。也可用累积量：$f_1=g_1=0$，若公式的一项非零，则 $\pi$ 和 $K(\pi)$ 均无单点块，于是各自块数至多 $\lfloor n/2\rfloor$，总块数至多 $n$。这和 $|\pi|+|K(\pi)|=n+1$ 矛盾。所以每阶乘积累积量为零，矩累积量关系给出所有正阶矩为零。这个结论不意味着代数元素 $ab$ 必为零。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解。** 投影满足 $a^2=a,b^2=b$，故 $f_1=p,f_2=p-p^2,g_1=q,g_2=q-q^2$。由练习 11.2，
$$
m_1=pq,\qquad
m_2=(pq)^2+(p-p^2)q^2+p^2(q-q^2)=pq(p+q-pq).
$$
迹的循环性使这两项也等于 $a^{1/2}ba^{1/2}$ 的矩。当 $p=q=1/2$，$m_1=1/4,m_2=3/16$，方差为 $3/16-(1/4)^2=1/8$。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解。** $a$ 的特征值为 $1,2$，$b$ 的特征值为 $1,3$，都正定，而
$$
ab=\begin{pmatrix}2&1\\2&4\end{pmatrix},\qquad
a^{1/2}ba^{1/2}=\begin{pmatrix}2&\sqrt2\\\sqrt2&4\end{pmatrix}.
$$
前者非对称，后者是正自伴矩阵。两者迹均为 $6$；平方时两个对角元均分别为 $6,18$，平方的迹同为 $24$。归一化后对应的两个迹矩是 $3,12$。一般的迹矩相等来自循环性，只有从边际律确定这些数值时才需要自由性。

</div>

## 第十二章　把自由乘法的分拆表写成一次函数相乘

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解。** 标量的 $\psi_a(z)=cz/(1-cz)$，所以 $\psi_a^{\langle-1\rangle}(u)=u/(c(1+u))$，从而 $S_a=1/c$。对任意均值非零的量 $b$，其缩放 $cb$ 满足 $\psi_{cb}(z)=\psi_b(cz)$，复合逆于是除以 $c$，正给 $S_{cb}=S_b/c$。这与乘法公式相合；在正实现中也有 $(c1)^{1/2}b(c1)^{1/2}=cb$，即把谱按 $x\mapsto cx$ 推前，不需另作随机混合。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解。** 第 $n$ 阶累积量在缩放后为 $\lambda c^n$，所以 $f(z)=\lambda c z/(1-cz)$。解 $u=f(z)$ 得 $f^{\langle-1\rangle}(u)=u/[c(\lambda+u)]$，故
$$
S(u)=\frac{1}{c(\lambda+u)}.
$$
常数项为 $1/(c\lambda)$，取倒数得到一阶矩 $c\lambda$，与一阶累积量完全相同。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解。** 每份的 $S(u)=1/(1+u)$，所以三份依次卷积后 $S(u)=1/(1+u)^3$。由式（12.1）得到 $\psi^{\langle-1\rangle}(u)=u/(1+u)^4$，故 $w=\psi(z)$ 满足 $w=z(1+w)^4$。比较一次、二次项得 $m_1=1,m_2=4$。例题 12.3 的形式留数推导同样适用，只需把指数 $3$ 换成 $4$，得到 $m_n=n^{-1}\binom{4n}{n-1}=(3n+1)^{-1}\binom{4n}{n}$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解。** 每个正阶矩都是 $p$，所以 $\psi(z)=pz/(1-z)$、$\psi^{\langle-1\rangle}(u)=u/(p+u)$，$S(u)=(1+u)/(p+u)$。两投影谱的乘法后
$$
\psi^{\langle-1\rangle}(u)=\frac{u(1+u)}{(p+u)(q+u)}
=\frac{u}{pq}+\frac{pq-p-q}{(pq)^2}u^2+O(u^3).
$$
将 $u=m_1z+m_2z^2+O(z^3)$ 代入并逐阶系数与 $z$ 比较，得 $m_1=pq$、$m_2=pq(p+q-pq)$，与练习 11.4 一致。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解。** 先反演 $f_a$ 的头两项，有 $f_a^{\langle-1\rangle}(u)=u/\alpha-a_2u^2/\alpha^3+O(u^3)$。于是
$$
S_a(u)S_b(u)=\frac1{\alpha\beta}
-\left(\frac{a_2}{\alpha^3\beta}+\frac{b_2}{\alpha\beta^3}\right)u+O(u^2).
$$
乘积的一阶累积量由常数项读出为 $\alpha\beta$，一次系数按同样的逆公式等于 $-\kappa_2(ab)/(\alpha\beta)^3$，故 $\kappa_2(ab)=a_2\beta^2+\alpha^2b_2$。若 $\alpha=0$ 且 $f_a$ 的首项次数至少二，那么与任何零常数项的普通幂级数复合后仍不会产生一次项；因而 $f_a^{\langle-1\rangle}$ 在此类级数中不存在，不能用这一路 $S$ 乘法。上章的分拆公式仍成立。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**13.1 解。** 该对称律在 $-1,1$ 上等权，前四个矩依次为 $0,1,0,1$。中心化消掉单点块，所以 $\kappa_1=0,\kappa_2=1,\kappa_3=0$；四阶由一个四元块和两种非交叉配对组成，故 $\kappa_4=1-2=-1$。应用 (13.1) 后，$S_N$ 的前四矩是 $0,1,0,2-1/N$。前三个都与半圆相同，而有限 $N$ 的第四矩不同。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**13.2 解。** 对任意 $A>2$，用第 $2r$ 阶矩给 $\mu\{|x|\ge A\}\le C_r/A^{2r}\le(4/A^2)^r$。令 $r\to\infty$ 得到这一事件概率为零，再让 $A\downarrow2$，支撑只能在 $[-2,2]$。相反，对 $M>2$，在 $\pm M$ 各放 $1/(2M^2)$ 的质量，剩下放在零，二阶矩恒为一，却在远离该区间处保留正质量。统一方差只控制尾质量，不让每个近似的支撑立刻截断。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**13.3 解。** 所有权重平方和恰为一，方差也是一，且最大权重
$$
\frac{N}{\sqrt{N(N+1)(2N+1)/6}}=O(N^{-1/2})\longrightarrow0 .
$$
固定的有界谱律给一致的算子范数，因此可以用命题 13.3。三阶累积量是
$$
\kappa_3(X_1)\frac{\sum_{j=1}^N j^3}{(\sum_{j=1}^N j^2)^{3/2}}
=\kappa_3(X_1)\frac{[N(N+1)/2]^2}{[N(N+1)(2N+1)/6]^{3/2}}.
$$
分子首项 $N^4/4$、分母首项 $N^{9/2}/3^{3/2}$，故要求的极限为 $(3\sqrt3/4)\kappa_3(X_1)$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**13.4 解。** 因单点块权重为零，五个位置只能放成一个五元块或一个二元块加一个三元块。两个块时，二元块若不是圆上相邻的点对，它的弦两侧都会有三元块的点，必与把三元块连起来的边交叉；若是相邻点对则可行。圆上恰有五个相邻点对（含首尾），所以有五种。于是
$$
\varphi(S_N^5)=\kappa_5(S_N)+5\kappa_3(S_N)\kappa_2(S_N)
=N^{-3/2}\kappa_5(X_1)+5N^{-1/2}\kappa_3(X_1).
$$
上式的第一项对应单块，第二项对应所有这五个分拆，不得将交叉的点对也算入。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**13.5 解。** 每行取一组自由同分布的 $\{-1,1\}$ 等权型元，权重为 $(1,0,\ldots,0)$。这一组构造可以由第八章的自由实现得到；也可取一列固定的自由元，然后在第 $N$ 行只拿前 $N$ 项。算子范数一、总加权方差一，但求和就是该行第一个元，谱律恒为等权两点，不收敛到半圆。此时 $\max|a_{N,j}|=1$，所以高阶累积量上界中的 $\max|a_{N,j}|^{r-2}$ 不趋零；实际上四阶累积量恒为 $-1$。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**14.1 解。** 写 $Y=pXp$、$b=\tau(X)$。一阶式给 $\tau_p(Y)=b$；二阶给 $\kappa_2^{(p)}(Y)=t(\tau(X^2)-b^2)$。将一阶平方加回去，得
$$
\tau_p(Y^2)=t\tau(X^2)+(1-t)b^2 .
$$
当 $t=1$ 时两个矩恢复原值；当 $t\downarrow0$ 时，均值不变而二阶矩趋于 $b^2$，未再放大尺度的方差趋于零。只有经过 $\sqrt t$ 的再归一化，才保留非退化的波动。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**14.2 解。** 半圆律除了均值与方差外，高阶自由累积量均为零。因此压缩后仍是半圆，均值 $b$，方差 $t\sigma^2$，支撑为 $[b-2\sigma\sqrt t,b+2\sigma\sqrt t]$。在角代数中减去 $bp$ 只是平移到中心零，支撑变成 $[-2\sigma\sqrt t,2\sigma\sqrt t]$，方差仍为 $t\sigma^2$。再除以 $\sigma\sqrt t$ 才得到支撑 $[-2,2]$、方差一的标准半圆律。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**14.3 解。** 压缩后第 $r$ 阶是 $t^{r-1}\lambda a^r=(\lambda/t)(ta)^r$。因此对应的自由泊松速率是 $\lambda/t$，跳幅是 $ta$。一阶累积量仍为 $\lambda a$；二阶由 $\lambda a^2$ 变为 $t\lambda a^2$。两种律都是紧支撑正谱律，识别累积量后即可由矩唯一性认出分布。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**14.4 解。** 直接计算 $pXp=p^3=p$，它在角代数中是单位，所以均值 $\tau_p(p)=1$。若误用 (14.1) 的一阶式，右边却是 $\tau(X)=t<1$。这里 $p,X$ 并不自由：$\tau(pX)=t$，而两边均值之积是 $t^2$。不能在证明中把相同的投影同时当作两个独立的颜色并删除混合块。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**14.5 解。** 原来的均值为零、方差为一、四阶自由累积量为 $-1$。式 (14.3) 给 $\kappa_2^{(p_t)}(Z_t)=1$、$\kappa_4^{(p_t)}(Z_t)=-t$。加上两个非交叉配对，得到 $\tau_{p_t}(Z_t^4)=2-t$。取 $t=1/N$ 即为上一章的 $2-1/N$，但这只是一个检查。完整证明对每个 $r$ 比较 (14.3) 与 (13.1)，两者的累积量都等于 $N^{1-r/2}\kappa_r(X)$，因此所有矩逐项对应，再由紧支撑的矩唯一性得到同谱；不能由方差与四阶矩两个数便下这个结论。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解答。** 两个分式合并给 $G_\mu(w)=(w-3/2)/[w(w-2)]$。取倒数、用多项式除法，得 $h_\mu(w)=-1/2-(3/4)/(w-3/2)$。均值是 $2/4=1/2$，二阶原点矩是 $4/4=1$，方差为 $3/4$。在 $i$ 点，$h_\mu(i)=(-2+3i)/13$：虚部为正，而且 $|h_\mu(i)+1/2|=(3/4)/|i-3/2|=3/(2\sqrt{13})<3/4$，符合 (15.1)。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解答。** $G_{\delta_a}(w)=(w-a)^{-1}$，故 $h_{\delta_a}(w)=-a$ 恒定。以 $\nu$ 作外层反馈时 $f_z(w)$ 恒等于 $z-a$，一次更新就到固定点 $\omega_\mu(z)=z-a$，不取决于输入或 $\mu$ 的形状。另一边 $\omega_\nu(z)=z+h_\mu(z-a)=a+F_\mu(z-a)$。代回 $F_\nu(\omega_\nu)=\omega_\nu-a$，就得到平移后的变换。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解答。** 半圆反馈为 $h_\nu(w)=-tG_\nu(w)$，故 $\omega_\mu=z-tq$。由 $F_\nu(\omega_\nu)=q^{-1}$ 和 $F_\nu(w)=w-tG_\nu(w)$，得到 $\omega_\nu=q^{-1}+tq$。两式相加减 $z$ 等于 $q^{-1}$，符合定理。例取 $\mu=\delta_0,t>0$，则 $q=G_\nu(z)$、$\omega_\nu=z$，而 $q$ 在上半平面内不为零，故 $\omega_\mu=z-tq$ 与 $\omega_\nu$ 不同。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解答。** 两条互相交换的次从属方程完全相同，交换两个解后仍是一个解；唯一性使其相等。由 $h(w)=-1/w$，共同的 $\omega$ 满足 $\omega=z-1/\omega$，即 $\omega^2-z\omega+1=0$。在无穷远处 $\omega\sim z$，所以 $\omega=(z+\sqrt{z^2-4})/2$，平方根取近于 $z$ 的分支。由 $F=2\omega-z$，得 $F(z)=\sqrt{z^2-4}$。在 $z=i$ 取虚部为正的 $\omega$，给 $\omega=i(1+\sqrt5)/2$、$G=1/(i\sqrt5)=-i/\sqrt5$。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解答。** 写 $A=h_\mu'(\omega_\mu(z))$、$B=h_\nu'(\omega_\nu(z))$，则 $\omega_\nu'=1+A\omega_\mu'$ 且 $\omega_\mu'=1+B\omega_\nu'$。消去 $\omega_\nu'$ 得 $\omega_\mu'=(1+B)/(1-BA)$。链式法则给 $BA=f_z'(\omega_\mu(z))$，第十五章固定点处的严格收缩给 $|BA|<1$，故分母不为零。这个论证只在 $\Im z>0$ 有效，没用到实轴导数。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解答。** 对 $(0,0)$，质量和为 $19/20<1$。对和为 $1$ 的两对，$(0,1)$ 的质量和是 $29/20$，给质量 $9/20$；$(1,0)$ 的质量和为 $11/20$，不给原子。对 $(1,1)$，质量和为 $21/20$，给位置 $2$ 的质量 $1/20$。故自由和在 $1,2$ 有这两个原子，另外 $1/2$ 的质量无原子，本章不判定其密度。经典卷积按概率乘积在 $0,1,2$ 处分别给 $7/40,24/40,9/40$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解答。** $(2+iy)^2-4=4iy-y^2$，其模长是 $y\sqrt{16+y^2}$，故 $|G(2+iy)|\sim1/(2\sqrt y)$。但是 $|iyG(2+iy)|\sim\sqrt y/2\to0$。按 (16.1)，若有质量为 $m>0$ 的原子，$G(2+iy)$ 的模长应像 $m/y$ 一样增长；这里只发散到平方根的级别，不能读成正质量。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解答。** 代入原子变换 $G_\eta(w)=1/(w-a)$。在 $w=a+iy$ 有 $iyG_\eta(w)=1$；在 $w=a+\sqrt y+iy$ 为 $i\sqrt y/(1+i\sqrt y)\to0$。两条路径的 $(w-a)G_\eta(w)$ 则恒为一。差异不在于质量变化，而在于只乘上竖直位移时，舍弃了横向位移，所以 (16.2) 中还要乘 $i\Im w/(w-a)$。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解答。** 由例 16.4，对于 $n=1,2,3,4$，$0$ 处质量依次为 $4/5,3/5,2/5,1/5$。位置 $1$ 只在 $n=1$ 时还有 $1/5$ 的原子：当 $n\ge2$，$(1/5)n-(n-1)\le0$。当 $n=5$ 后 $0$ 的阈值也不严格满足，$n=5,6$ 没有原子，更没有由不同输入点混合产生的新原子。独立和始终是 $\operatorname{Binomial}(n,1/5)$，在每个 $k=0,\ldots,n$ 的质量都为 $\binom nk(1/5)^k(4/5)^{n-k}>0$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解答。** 两个原子的和为 $1$，质量相加减一给 $m=7/20>0$。按 (16.3)，$\Im\omega_\mu(1+iy)/y\to(3/4)/(7/20)=15/7$，而 $\Im\omega_\nu(1+iy)/y\to12/7$。两值之和 $27/7$ 正是 $1+1/m$。只有两个原子的质量进入这两个斜率，剩余质量的分布只改变更细的误差等性质，不改此极限。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

置 $s=a+b$。在 $w=m_1/z+m_2/z^2+m_3/z^3+O(z^{-4})$ 代入 (17.1) 后，$z^{-2}$ 系数为 $2m_1m_2-m_1^2+m_3-sm_2$，所以
$$
m_3=(s-2m_1)m_2+m_1^2
=ab\{(a+b-2ab)(a+b-ab)+ab\}.
$$
在 $a=b=1/2$ 时得 $m_3=5/32$。独立地，角代数中代入 $x=\sin^2 t$，第三矩为 $(2/\pi)\int_0^{\pi/2}\sin^6 t\,dt=(5/6)(3/4)(1/2)=5/16$；全迹还要乘 $a=1/2$，因为其余只有零点质量，结果一致。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

$x_-=0$ 等价于 $a(1-b)=b(1-a)$，即 $a=b$。又有 $1-x_+=[\sqrt{(1-a)(1-b)}-\sqrt{ab}]^2$，故 $x_+=1$ 等价于 $a+b=1$。当 $x_-=0$ 时，(17.3) 用分子 $\sqrt{x}$ 抵消分母的一半次幂，密度按 $x^{-1/2}$ 发散；另一端仿此是 $(1-x)^{-1/2}$。这些函数在足够小的端点邻域中可积且所占质量趋零，故不产生原子。全迹仍可能在零点另有原子，它独立于连续密度，由 (17.2) 的极限决定。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

两项平方根分别是 $3/4,1/4$，故带为 $[1/4,1]$。原子为 $3\delta_0/4$，在 $1$ 处质量为零，剩下连续质量 $1/4$。$P$ 角中零原子是 $(3/4-1/4)/(3/4)=2/3$，连续质量 $1/3$。交换后全迹带和各质量都不改；新角空间只有全迹的 $1/4$，全迹零点质量恰好都在新角外，故角内零原子消失，连续质量变为一。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

$x_-=0$、$x_+=3/4$；全迹原子是 $\delta_0/4+\delta_1/2$，连续质量 $1/4$。去掉角外的零并乘 $4/3$，角谱是
$$
\frac23\delta_1+\mathbf1_{(0,3/4)}(x)
 \frac{2\sqrt{(3/4-x)x}}{3\pi x(1-x)}\,dx .
$$
取一阶矩可直接从算子算：$\tau(PQP)/a=ab/a=b=3/4$。因此连续部分给一阶矩 $3/4-2/3=1/12$，即在连续部分的条件下均值为 $1/4$；这与 $1$ 处原子一起组成 $3/4$。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

此时 $PQP=P$，全迹谱为 $(1-a)\delta_0+a\delta_1$，均值为 $a$；角内 $P$ 是单位，谱为 $\delta_1$，均值为一。如果两投影自由，中心化交替乘积的一阶迹 $\tau[(P-aI)(Q-aI)]$ 应为零；今为 $\tau[(P-aI)^2]=a(1-a)>0$。自由公式反会给全迹均值 $a^2$，与 $a$ 不同。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

$a+b-1=5/12$、$a-b=1/12$，故 $m_{11}=5/12,m_{10}=1/12,m_{01}=m_{00}=0$。从 $a$ 里去掉 $m_{10}+m_{11}=1/2$ 得 $u=1/4$，即两个通用副本各为 $1/4$。和的原子为 $\delta_1/12+5\delta_2/12$；差的为 $5\delta_0/12+\delta_1/12$。每个算子有两支推前，各占 $1/4$，所以连续部分各占一半。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

秩一投影 $Q$ 的对角元是 $9/25,16/25$，非对角元为 $12/25$，故三矩阵为
$$
\frac1{25}\begin{pmatrix}34&12\\12&16\end{pmatrix},\qquad
\frac1{25}\begin{pmatrix}16&-12\\-12&-16\end{pmatrix},\qquad
\frac1{25}\begin{pmatrix}0&12i\\-12i&0\end{pmatrix}.
$$
第一矩阵减单位后迹为零且平方为 $(9/25)I$；第二、第三矩阵的平方依次为 $(16/25)I$、$(144/625)I$，迹也为零。它们的谱依次是 $1\pm3/5$、$\pm4/5$、$\pm12/25$，与 $x=9/25$ 的通用块一致。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

角内未归一化密度为 $1/(2\pi\sqrt{x(1-x)})$，没有额外原子。对差，$y=\pm\sqrt{1-x}$ 在每半轴反解 $x=1-y^2$，Jacobian 为 $2|y|$，得到 $1/[\pi\sqrt{1-y^2}]$，支撑 $(-1,1)$。对交换子正支，$0<y<1/2$ 上反解为 $x_\pm(y)=(1\pm\sqrt{1-4y^2})/2$，每个 Jacobian 大小是 $2y/\sqrt{1-4y^2}$。两个原像处的密度都为 $1/(2\pi y)$，相加得 $2/[\pi\sqrt{1-4y^2}]$。负支关于零对称，所以完整密度在 $(-1/2,1/2)$ 为 $1/[\pi\sqrt{1/4-y^2}]$。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

等迹给带为 $[0,4a(1-a)]=[0,15/64]$，其中 $x<1/2$，$x(1-x)$ 严格递增。故范数为 $\sqrt{(15/64)(49/64)}=7\sqrt{15}/64<1/2$。每支的质量 $u=1/16$；没有推前额外给零原子，所以零原子质量是 $1-2/16=7/8$。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

将负的交换子平方展开，利用 $P^2=P,Q^2=Q$ 与迹的循环性：
$$
\tau[(i(PQ-QP))^2]
=\tau(PQP)+\tau(QPQ)-\tau(PQPQ)-\tau(QPQP)
=2\tau(T)-2\tau(T^2).
$$
自由情形代入 $\tau(T)=ab,\tau(T^2)=ab(a+b-ab)$，得 $2ab(1-a)(1-b)$；所给数值是 $2(1/5)(2/5)(4/5)(3/5)=48/625$。这里迹平方会把所有通用方向纳入，和只看最大的一个谱值不同。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解 19.1。** 对称性给 $m_1=m_3=0$，$m_2=m_4=1$，于是 $\kappa_1=\kappa_3=0$、$\kappa_2=1$。在四阶矩中，除单块外只剩两个非交叉配对，故 $\kappa_4=m_4-2\kappa_2^2=-1$。在式（19.1）取多项式 $p(x)=x^2$，条件正性要求 $\kappa_4\ge0$，矛盾。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解 19.2。** 由引理 19.2，$\|e\|^2=\kappa_2$、$\langle e,Te\rangle=\kappa_3$、$\|Te\|^2=\kappa_4$，所以结论是 Cauchy–Schwarz。若取等且 $e\ne0$，则 $Te=a e$，由内积得到 $a=\kappa_3/\kappa_2$（为实数）。因而 $T^j e=a^j e$，给
$$
\kappa_m=\kappa_2 a^{m-2},\qquad m\ge2.
$$
当 $m=2$ 时，因子 $a^0$ 按一处理，即使 $a=0$。一阶累积量不受这个等号约束。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解 19.3。** 用单位长度基底 $u_0=\Omega,u_1,u_2,\dots$，$X u_0=\sqrt v\,u_1$，而 $Xu_k=\sqrt v\,u_{k+1}+a u_k+\sqrt v\,u_{k-1}$（$k\ge1$）。因此
$$
X^2u_0=v u_0+a\sqrt v\,u_1+v u_2.
$$
二阶矩即其真空系数 $v$。三阶矩只由 $u_1$ 作用后回到真空，故为 $av$。四阶矩由自伴性等于 $\|X^2u_0\|^2=2v^2+a^2v$。因此也能事后验证 $\kappa_4=a^2v$，而非整个四阶矩。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解 19.4。** 半内积为 $\langle p,q\rangle=\overline{p(-1)}q(-1)+2\overline{p(2)}q(2)$，所以零空间恰是同时在 $-1,2$ 消失的多项式，即 $(x+1)(x-2)$ 的倍数。评估映射 $[p]\mapsto(p(-1),\sqrt2\,p(2))$ 等距到 $\mathbb C^2$，且因一次插值而满。于是 $T=\operatorname{diag}(-1,2)$，$e=(1,\sqrt2)$，$\|T\|=2$。例如 $\langle e,T e\rangle=-1+4=3$，与规定的 $\kappa_3$ 一致。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解 19.5。** 将变量变为 $a+bX$：由第八章的仿射规则，一阶累积量变成 $a+b\kappa_1$，$m\ge2$ 时变为 $b^m\kappa_m$。在式（19.1）中这相当于将 $c_i$ 换为 $b^i c_i$，故保持正性。若 $b\ne0$，逆仿射也可用同一证明；若 $b=0$，得到点质量，矩阵为零而自由无限可分。平移只改均值，故条件正性不应牵涉一阶累积量；点质量的这一阶可为任意实数。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解 20.1。** 代入式（20.2），得 $R_\mu(w)=w/(1+w)+2w/(1-2w)$。二、三、四阶累积量分别为 $\tau$ 的零、一、二阶矩，即 $3,3,9$。因为 $\gamma=0$，四阶矩中只有单个四块和两种非交叉配对有贡献，所以 $m_4=9+2\cdot3^2=27$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解 20.2。** 令 $\lambda=w/a^2$。固定跳幅 $a$ 的自由复合泊松律对应 $\operatorname{FCP}(\lambda,\delta_a)$，其参数为 $(\lambda a,w\delta_a)$。取方差为 $v$、均值为 $\gamma-\lambda a$ 的半圆律，其参数是 $(\gamma-\lambda a,v\delta_0)$。两律的累积量逐阶相加恢复 $(\gamma,v\delta_0+w\delta_a)$，因此其卷积就是所需分布。若 $v=0$ 或 $w=0$，对应部分退化为点质量，等式仍成立。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解 20.3。** 上半平面的点不可能使实数 $s$ 满足 $1-sz=0$。在任何上半平面紧子集与 $\tau$ 支撑的积上，$|1-sz|$ 有正下界，所以可在积分号下作复微分。由
$$
\operatorname{Im}\frac{z}{1-sz}=\frac{\operatorname{Im}z}{|1-sz|^2}
$$
及 $\gamma$ 为实，积分虚部非负。只要 $\tau$ 有正总质量，每个 $s$ 的被积虚部都严格正，所得也严格正；若 $\tau=0$，$R_\mu$ 是实常数。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解 20.4。** 跳跃律对称，极限累积量为奇阶零、偶阶 $\lambda$，所以 $m_4=\lambda+2\lambda^2$。单份 $\nu_N$ 有 $m_2=m_4=\lambda/N$，前两项非零偶累积量为 $\kappa_2=\lambda/N$、$\kappa_4=\lambda/N-2(\lambda/N)^2$。加 $N$ 份给 $\kappa_2=\lambda$、$\kappa_4=\lambda-2\lambda^2/N$，因此
$$
m_4(\nu_N^{\boxplus N})=\lambda+2\lambda^2-2\lambda^2/N.
$$
有限 $N$ 的四阶矩比极限小 $2\lambda^2/N$。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解 20.5。** 由一、二阶累积量公式，$Y_t\sim\mu_t$ 有 $\mathbb E Y_t=t\gamma$、$\operatorname{Var}(Y_t)=t\tau(\mathbb R)$，故 $\mathbb E Y_t^2=t\tau(\mathbb R)+t^2\gamma^2\to0$。对任意 $\varepsilon>0$，Markov 不等式给 $\mu_t(|x|\ge\varepsilon)\le\mathbb E Y_t^2/\varepsilon^2\to0$；这就给在零点的弱收敛（可对有界连续测试函数在小邻域和补集分别估计）。对于每个 $t>0$，$t^{-1}$ 倍的方差为 $\tau(\mathbb R)$，即生成测度的总质量，而不是均值参数 $\gamma$。

</div>

## 第二十一章

[返回章末习题](21_typed_fock_trees_and_vector_dyson_equation.md#习题)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

方程 $ag^2-zg+1=0$ 给 $(z\pm\sqrt{z^2-4a})/(2a)$，以平方根在虚轴远端满足 $\sqrt{z^2-4a}/z\to1$ 为约定。减号的解近似 $1/z$；加号近似 $z/a$，在上半虚轴虚部为正，不能是根测度的柯西变换。由递推 $m_{k+1}=a\sum_{j=0}^k m_jm_{k-j}$，得到 $m_1=a$、$m_2=2a^2$、$m_3=5a^3$、$m_4=14a^4$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

根型二只有单节点，所以 $\mu_2=\delta_0$、$g_2=1/z$。根型一长出唯一的子节点二，边振幅为 $\sqrt a$，此后不能再生长；两点邻接阵 $\begin{pmatrix}0&\sqrt a\\\sqrt a&0\end{pmatrix}$ 的本征值为 $\pm\sqrt a$，根向量在两本征方向各有一半平方投影。因此 $\mu_1=\tfrac12(\delta_{\sqrt a}+\delta_{-\sqrt a})$，$g_1=z/(z^2-a)$，也正是 (21.2) 的值。$S$ 只管节点如何生子，实际树上的退回边由伴随给出，所以邻接阵自伴与 $s_{12}\ne s_{21}$ 不冲突。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

(21.3) 在 $k=0$ 给 $m_{\alpha,1}=r_\alpha$；在 $k=1$ 有两种首次回返时刻，给 $m_{\alpha,2}=\sum_\beta s_{\alpha\beta}(r_\alpha+r_\beta)=r_\alpha^2+\sum_\beta s_{\alpha\beta}r_\beta$。指定矩阵两个行和都是三，因此二阶矩均为三，四阶矩均为 $3^2+3\cdot3=18$。生成树的类型不同不妨碍这些根矩相同。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

先由双模性质移出最外两项：因为最右的 $M_{b_2}$ 作用于入射根向量，最左的 $M_{b_0}$ 在根系数被读出时只作用于同一根，得到 $b_0\,E_B(HM_{b_1}H)\,b_2$。中间类型为 $\beta$ 的子节点给权 $s_{\alpha\beta}$，其中 $M_{b_1}$ 读 $b_{1,\beta}$。故第 $\alpha$ 坐标为 $b_{0,\alpha}b_{2,\alpha}\sum_\beta s_{\alpha\beta}b_{1,\beta}$。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

从根走到深度 $N+1$ 至少走 $N+1$ 步，再回来至少同样多步。所以长度严格小于 $2N+2$ 的闭游走全在截断树中，而且边振幅不变，故次数 $0,1,\ldots,2N+1$ 的矩完全相同。所有奇次矩不论截断与否本来也都零。若存在通向深度 $N+1$ 的正权路径，则沿路径来回的长度 $2N+2$ 游走权为正，故一般不能保证下一偶次矩仍相同。

</div>

## 第二十二章

[返回章末习题](22_alternating_jacobi_links_spectral_gap_and_boundary_atom.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

$\ell=(1-2)^2=1$，$u=(1+2)^2=9$，所以两种根的开谱带都是 $(-3,-1)\cup(1,3)$（支撑闭包包含端点）。第一型根另有零点原子 $1-1/4=3/4$，第二型根没有。第一条边在第一型振幅为一，在第二型振幅为二，所以从根出发只走两步并回来的权分别为 $1$ 与 $4$，即两份根谱的二阶矩。较弱首边所处的第一型确是带原子的那一种。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

两式此时相同，(21.2) 合为 $g=1/(z-a g)$，取负虚部的解 $g=(z-\sqrt{z^2-4a})/(2a)$（平方根在无穷远近似 $z$）。在 (22.2) 中 $\ell=0$，对 $0<|x|<2\sqrt a$ 可消去分子分母的 $|x|$，得到 $\sqrt{4a-x^2}/(2\pi a)$；延拓到 $x=0$ 给普通半圆密度。原子公式给 $(1-a/a)_+=0$，两带在零点相接，不再有正宽的内谱隙。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

末节点是偶数 $2m$，最后一行只要求前一奇坐标为零，这已经由根起递推得到；故零空间始终是一维，向量的偶坐标为 $(-\sqrt{a/b})^j\psi_0$（$0\le j\le m$），其余为零。根处原子就是归一化后的根坐标平方，即 $\left(\sum_{j=0}^{m}(a/b)^j\right)^{-1}$。若 $a<b$，级数收敛为 $1/(1-a/b)$，概率趋于 $1-a/b$；若 $a=b$，质量为 $1/(m+1)$；若 $a>b$，分母随 $m$ 指数增长，质量也趋于零。单顶点 $m=0$ 给质量一。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

由 $zg_1-a g_1g_2=1$ 与 $zg_2-b g_1g_2=1$ 可知两式都等于 $g_1g_2/z$。密度公式给 $f_1/f_2=a/b$，故离开零点两测度之比也是 $a:b$。第一、第二总连续质量分别是 $1-(1-a/b)_+=\min(1,a/b)$ 和 $\min(1,b/a)$；它们满足同一比例。只要 $a\ne b$，小的那一份余下的质量就是零点原子。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

记第一、第二型的 $2k$ 阶矩为 $u_k,v_k$。初值 $u_0=v_0=1$，递推是 $u_{k+1}=a\sum_{j=0}^k v_j u_{k-j}$，$v_{k+1}=b\sum_{j=0}^k u_j v_{k-j}$。所以 $u_1=a,v_1=b$，$u_2=a(a+b),v_2=b(a+b)$，继而 $u_3=a[u_2+bu_1+v_2]=a(a^2+3ab+b^2)$。平方谱的 $k$ 次矩正是原谱的 $2k$ 次矩，因而所求前三项就是 $u_1,u_2,u_3$。

</div>

## 第二十三章　自由差商、共轭变量与原子障碍

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

差商为 $x^3+x^2y+xy^2+y^3-x-y$，代入 $y=x$ 得 $4x^3-2x$。令 $m_j=\int x^j\,d\mu(x)$，双积分各乘幂项分开，因而
$$
\int \xi_\mu(x)(x^4-x^2)\,d\mu(x)=2m_3+2m_1m_2-2m_1.
$$
若测度关于原点对称，则 $m_1=m_3=0$，结果为零。只知道均值为零还不够，第三矩未必也为零。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

中心半圆有 $m_1=m_3=m_5=0$、$m_2=v$、$m_4=2v^2$。在 $x^3$ 测试中，左边是 $m_4/v=2v$，右边由三个差商项给 $m_2+m_1^2+m_2=2v$；在 $x^4$ 测试中，左边是 $m_5/v=0$，右边 $2m_3+2m_1m_2=0$。仿射公式给 $\xi_Y=-X/(3v)=(Y-2)/(9v)$，其平方均值为 $1/(9v)$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

方差与信息的积是 $(1/4)\cdot4=1$，由等号定理可知分布是均值 $2$、方差 $1/4$ 的半圆，共轭变量为 $4(x-2)$。中心四阶矩为 $2(1/4)^2=1/8$，中心奇数矩为零。以 $x=2+(x-2)$ 展开四次方，得原点四阶矩
$$
2^4+6\cdot 2^2\cdot\frac14+\frac18=\frac{177}{8}.
$$

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

取 $p(x)=(x-a)(x-b)^2$。它在两个支撑点都为零，故任何代表函数给出的左端都为零。两个非对角点上的差商也为零，但 $p'(a)=(a-b)^2$ 而 $p'(b)=0$。右端即 $w^2(a-b)^2>0$。这和（23.1）矛盾，也表明在含原子的分布上，对角线的导数值不可删除。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

设 $\mu(dx)=dx/2$。在 $|x-y|>\epsilon$ 上，将第二项交换 $x,y$ 后，两项相同，所以截断积分等于
$$
2\int p(x)\left[\int_{|x-y|>\epsilon}\frac{d\mu(y)}{x-y}\right]d\mu(x).
$$
对 $-1<x<1$，逐段积分可知中括号乘二等于
$$
\log\max(1+x,\epsilon)-\log\max(1-x,\epsilon).
$$
当 $\epsilon\downarrow0$，它趋于 $\log((1+x)/(1-x))$。对 $0<\epsilon<1$，绝对值受 $|\log(1+x)|+|\log(1-x)|$ 支配，该量可积。原截断差商也受多项式在区间上的导数上界支配，且对角线没有质量。两边取极限表明 $\xi_\mu(x)=\log((1+x)/(1-x))$。端点附近仅有对数奇性，有限性可由 $\int_0^1|\log u|^2du=\int_0^\infty s^2e^{-s}ds<\infty$ 核对。这个共轭变量不是 $x$ 的常数倍（例如其导数 $2/(1-x^2)$ 非常数），故不达到等号。

</div>

## 第二十四章　自由和的投影、Stam 不等式与半圆平滑

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

在形式表达式 $(X+Y)(X+Y)(X+Y)$ 的每个位置，只有选取该位置的 $X$ 才有导数；删掉它以后，前后所有位置仍可以独立选 $X$ 或 $Y$。所以
$$
\partial_X(S^3)=1\otimes S^2+S\otimes S+S^2\otimes1.
$$
由引理 24.1 取双迹，得到 $\tau(\xi_X S^3)=2\tau(S^2)+\tau(S)^2$。推论 24.2 说明用 $\xi_S$ 作同一测试也给相同数值。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

在 $\alpha+\beta=1$ 下需最小化 $2\alpha^2+3\beta^2$。把 $\beta=1-\alpha$ 代入，配方得 $5(\alpha-3/5)^2+6/5$，故最优的是 $\alpha=3/5,\beta=2/5$，上界为 $\Phi(X+Y)\le6/5$。若达到它，Stam 不等式取等，两变量各为半圆，均值不由信息确定。它们的方差分别是 $1/2$ 和 $1/3$；此时总和的方差 $5/6$ 也核对了信息 $6/5$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

$\operatorname{Var}(X)=1$，于是
$$
\frac1{1+t}\le\Phi(X+G_t)\le\frac1t.
$$
虽然 $X$ 有原子，但上界已证明和的共轭变量存在。记 $S=X+G_t$。四次展开中，只出现一个任意种类字母的混合项都因迹的循环性和该字母中心化而没贡献。两个字母各出现两次的六项中，两项交替次序由自由性为零，其余四项经循环移项都是 $\tau(X^2G_t^2)=\tau(X^2)\tau(G_t^2)=t$。因此
$$
\tau(S^4)=1+4t+2t^2.
$$
若 $S$ 为中心半圆，其第四矩应是 $2(1+t)^2=2+4t+2t^2$，与实际差一。故 $S$ 不是半圆，Cramér–Rao 等号不能取到，下界严格。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

若 $ab\ne0$，$aX$ 与 $bY$ 生成的多项式代数未变，仍自由。先用 Stam，再用仿射信息公式，
$$
\Phi(aX+bY)^{-1}\ge\Phi(aX)^{-1}+\Phi(bY)^{-1}
=a^2\Phi(X)^{-1}+b^2\Phi(Y)^{-1}.
$$
此时达到等号当且仅当 $aX,bY$ 都是半圆，也即原来两变量都是半圆。若 $a=0$、$b\ne0$，公式本身就是 $\Phi(bY)^{-1}=b^2\Phi(Y)^{-1}$，恒为等号，对 $X,Y$ 都不添分布形状约束。$b=0$ 同理。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

由（24.5）取倒数，得 $t\le\Phi(X+G_t)^{-1}\le t+\operatorname{Var}(X)$，所以 $J(t)$ 被夹在所要求的区间内。若 $0<s<t$，令一个方差 $t-s$ 的半圆增量与 $X,G_s$ 所在代数自由。$G_s+G_{t-s}$ 仍是方差 $t$ 的半圆，且和 $X$ 自由，因此它产生相同的 $X+G_t$ 分布。两份相加输入 $X+G_s$ 和 $G_{t-s}$ 都有有限信息且自由。由 Stam，
$$
\Phi(X+G_t)^{-1}\ge\Phi(X+G_s)^{-1}+(t-s).
$$
两边减 $t$ 就是 $J(t)\ge J(s)$。整个论证没有要求 $X$ 本身有共轭变量。

</div>

## 第二十五章　词的相乘，为什么会从两端消去相配的张量

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

直接用（25.1），
$$
W(h,k)=s(h)s(k)-\langle h,k\rangle I,
$$
$$
W(h,k,l)=s(h)s(k)s(l)
-\langle k,l\rangle s(h)-\langle h,k\rangle s(l).
$$
首尾的两字母之间还有一个字母，不可能从右往左作用时跨过它，直接湮灭被它盖住的向量。具体核对三次多项式的真空向量：先作用 $s(k)s(l)$，得到 $k\otimes l+\langle k,l\rangle\Omega$；再作用 $s(h)$，得到 $h\otimes k\otimes l$ 及两个一次项 $\langle h,k\rangle l+\langle k,l\rangle h$。从原式减去这两个一次项就已经只剩三阶张量，不需要首尾配对。由真空分离性，这也唯一确定了算子。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

第一对词的接缝是 $e_2,e_2$，内积一；下一对是 $e_1,e_1$，仍为一。因此
$$
W(e_1,e_2)W(e_2,e_1)
=W(e_1,e_2,e_2,e_1)+W(e_1,e_1)+I,
$$
取迹只剩常数一。第二对词的接缝是 $e_2,e_1$，内积零，所以所有正次数收缩都为零，
$$
W(e_1,e_2)W(e_1,e_2)=W(e_1,e_2,e_1,e_2),
$$
其迹为零。两者长度相同却有不同的常数部分，关键在于接缝方向及内积。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

由正规次序取伴随并反转次序，$a^\ast=b$、$b^\ast=a$。各对应张量长度相等，且 $e_1,e_2$ 正交归一，故
$$
\tau(a^\ast a)=\tau(b^\ast b)=1,\qquad
\tau(a^\ast b)=
\langle e_1\otimes e_2,e_2\otimes e_1\rangle=0.
$$
另一方面，$\tau(ab)=\tau(aa^\ast)=\tau(a^\ast a)=1$。迹平方内积含伴随，而普通乘积取迹没有这一层；两者配对的张量次序不同。不能因为长度相同，就把 $W(e_1,e_2)$ 和 $W(e_2,e_1)$ 识别成同一个向量。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

由 $W_0=I,W_1=X$ 与递推 $W_n=XW_{n-1}-W_{n-2}$，
$$
W_2=X^2-I,\qquad W_3=X^3-2X,\qquad
W_4=X^4-3X^2+I.
$$
所以 $X^2=W_2+W_0$、$X^3=W_3+2W_1$。因 $e$ 为单位向量，每个 $W_n$ 的平方范数等于一，不同等级互相正交。$X$ 自伴，故
$$
\tau(X^4)=\|X^2\|_2^2=1+1=2,\qquad
\tau(X^6)=\|X^3\|_2^2=1+4=5.
$$
与从半圆 Catalan 矩得到的结果一致。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

正交性使 $XY=W(e_1,e_2)$、$YX=W(e_2,e_1)$。根据第二题的两种乘法，$\tau(XYXY)=0$ 而 $\tau(XY^2X)=1$。同理交换 $X,Y$ 可得 $\tau(YXYX)=0$、$\tau(YX^2Y)=1$。因此将最后的平方保持原顺序展开，
$$
\tau((XY+YX)^2)=0+1+1+0=2.
$$
若误把 $XY=YX$，就既不能得到交替词的零迹，也无法解释两个混合项的非零贡献。

</div>

## 第二十六章　用一份独立半圆噪声，将每个张量等级按幂次缩小

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

用上章的单变量递推，将幂转成 Wick 等级。$X^3=W_3+2W_1$，故
$$
T_\rho(X^3)=\rho^3X^3+2\rho(1-\rho^2)X.
$$
又 $X^4=W_4+3W_2+2I$，所以
$$
T_\rho(X^4)=\rho^4X^4+3(\rho^2-\rho^4)X^2
+(2-3\rho^2+\rho^4)I.
$$
第一式取迹为零，因为 $X$ 和 $X^3$ 都是奇数阶中心半圆矩。第二式用 $\tau(X^4)=2,\tau(X^2)=1$ 取迹，得 $2\rho^4+3(\rho^2-\rho^4)+2-3\rho^2+\rho^4=2$。这核对了保迹性。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

由 $X=W_1$ 与 $X^2=W_2+I$，
$$
T_\rho(X^2)-T_\rho(X)^2=(1-\rho^2)I.
$$
参数范围为 $0\le\rho\le1$，因此差为非负标量算子，且恰在 $\rho=1$ 时为零。这是保单位完全正映射的平方不等式在具体变量上的实例。对于 $\rho<1$，这个反例足以排除乘法保持性；$\rho=1$ 时由（26.4）确实为恒等同态。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

写 $W_{i_1\cdots i_n}=W(e_{i_1},\ldots,e_{i_n})$。因为向量正交，$XY=W_{12}$、$XYX=W_{121}$，后一式也可直接由（25.1）核对。由接缝乘法，$XY^2X=W_{12}W_{21}=W_{1221}+W_{11}+I$。于是
$$
T_\rho(XY)=\rho^2XY,\qquad
T_\rho(XYX)=\rho^3XYX,
$$
$$
T_\rho(XY^2X)=\rho^4W_{1221}+\rho^2W_{11}+I
=\rho^4XY^2X+(\rho^2-\rho^4)X^2+(1-\rho^2)I.
$$
最后取 $\rho=0$，得 $T_0(XY^2X)=I$，正等于它的迹乘单位。后两项体现长度四的原始词含有低阶成分。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

三个 Wick 张量范数为一且等级分别为一、二、三，因此中心化元素
$$
a=2W(e_1)+3W(e_1,e_2)-W(e_2,e_2,e_2)
$$
满足
$$
\|S_t(a)\|_2^2=4e^{-2t}+9e^{-4t}+e^{-6t}.
$$
在 $t=0$ 的右导数为 $-8-36-6=-50$，故按能量定义 $\mathcal E(a)=25$。原方差为 $14$，严格小于能量；其差 $11$ 也可以逐项算成 $9(2-1)+(3-1)=11$。由于二次、三次部分均非零，对任意 $t>0$，$\|S_t(a)\|_2^2<14e^{-2t}$，而在 $t=0$ 这一衰减界取等。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

设 $\xi$ 长度 $n$、$\eta$ 长度 $m$。先用（26.3）再用（25.6），
$$
\tau(W(\xi)^\ast T_\rho(W(\eta)))
=\rho^m\delta_{n,m}\langle \xi,\eta\rangle.
$$
只有同一等级的内积可能非零，届时 $m=n$，且 $\rho^n$ 是实数，因此该式也等于 $\tau(T_\rho(W(\xi))^\ast W(\eta))$。由线性张成证明自伴性。两个参数的变换在每级只是乘实标量，故乘法可交换，并由迹平方连续性延拓。最后把中心化 $b$ 分解为有限个等级 $b=\sum_{n\ge1}W(\zeta_n)$。等式 $S_t(b)=e^{-2t}b$ 逐个正交投影，得到 $(e^{-nt}-e^{-2t})\zeta_n=0$。由于 $t>0$ 时这些因子只在 $n=2$ 为零，故 $b$ 只有二次等级（零元素也满足）。反向代入（26.3）即可核对。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

$p=4$ 时 $m_1=1$、$m_2=\binom82/7=4$、$m_3=\binom{12}3/10=22$、$m_4=\binom{16}4/13=140$，故方差 $m_2-m_1^2=3$。累积量公式此时等于三叉树计数，前三项为 $1,\binom62/5=3,\binom93/7=12$。它们不是矩列 $1,4,22,\ldots$，因为矩还含非交叉分拆中多块累积量的乘积。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

$p=3$ 的累积量为 $\kappa_1=1,\kappa_2=2,\kappa_3=5$（二叉树计数）。由非交叉分拆得 $m_1=\kappa_1=1$、$m_2=\kappa_2+\kappa_1^2=3$、$m_3=\kappa_3+3\kappa_2\kappa_1+\kappa_1^3=5+6+1=12$。代入 (27.2) 的矩式分别为 $1,3,12$，一致。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

取 $q=3,r=2,n=3$，式 (27.3) 给 $\frac{2}{11}\binom{11}{3}=30$。三叉树内部顶点数零到三的计数为 $(1,1,3,12)$；两树分配内部顶点数可为 $(0,3),(1,2),(2,1),(3,0)$。相应乘积数之和为 $1\cdot12+1\cdot3+3\cdot1+12\cdot1=30$，完全吻合。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

$p=3$ 给 $K_3=27/4$，半径 $4/27$；$p=4$ 给 $K_4=256/27$，半径 $27/256$。根据 (27.2) 的 Stirling 渐近，有 $\lim m_n^{1/n}=K_p$。若概率测度的支撑最大值严格小于 $K_p$，所有矩的 $n$ 次根均不超过那个较小值，矛盾。反过来若支撑大于此值，任何介于两者间的正数以上区间都有正质量，使矩根极限必须大于 $K_p$，也矛盾。故这是支撑右端点的精确值。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

由实际非负测度的积分，$0\le W(-t)\le1$。代入 (27.6) 得 $W(-t)^3=t(1-W(-t))\le t$，故 $W(-t)\le t^{1/3}\to0$。另一方面由 $\int t/(t+x)\,d\mu_3(x)$ 的支配收敛，极限等于零点原子质量，故该质量为零。无原子只是单点质量为零，与附近连续密度是否有界并不等价，例如可积密度在零附近按 $x^{-1/2}$ 增大仍无原子。要判断本测度的实际边缘行为，仍需分析其 Cauchy 变换在正实轴边界上的分支。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

$p=2$ 时 $\sin2\phi=2\sin\phi\cos\phi$，故 $X=4\cos^2\phi$、$R=2\cos\phi$。用 $f_2(X)=R\sin\phi/(\pi X)$ 消去 $\phi$，得到 $f_2(x)=\sqrt{(4-x)/x}/(2\pi)$。当 $x\downarrow0$，它等价于 $1/(\pi\sqrt x)$，正符合 $\sin(\pi/2)/\pi=1/\pi$。当 $x\uparrow4$，等价于 $\sqrt{4-x}/(4\pi)$；此时 $w_*=2$，$F''(w_*)=2$，第二个常数为 $\sqrt{2/2}/(4\pi)=1/(4\pi)$，一致。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

此处 $\sin3\phi=1$、$\sin2\phi=\sqrt3/2$、$\sin\phi=1/2$，故 $X=1/((1/2)(3/4))=8/3$、$R=2/\sqrt3$。所以 $w=1-i/\sqrt3$，而 $w^3=-8i/(3\sqrt3)$、$w-1=-i/\sqrt3$，相除恰得 $8/3$。密度为
$$
 \frac{R\sin\phi}{\pi X}=\frac{3}{8\pi\sqrt3}.
$$
这个根的虚部为负，确为上半平面 Cauchy 变换的边界所确定的根。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

$p=3$ 时 $K=27/4$、$w_*=3/2$，$F''(w_*)=2^3(3/2)^2=18$。所以零端渐近为 $(\sqrt3/(2\pi))x^{-2/3}$；右端为 $\frac1{\pi(27/4)}\sqrt{2/18}\sqrt{27/4-x}=\frac{4}{81\pi}\sqrt{27/4-x}$。后一个常数来自非退化临界点的平方根展开，前一个来自 $w\to0$ 时有理方程的 $p$ 次主导项。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

由零端无原子及绝对连续性，
$$
 \mu_p([0,\varepsilon])=\int_0^\varepsilon f_p(x)\,dx .
$$
给定任意相对误差 $\delta>0$，在充分小的正 $x$ 上，(28.7) 将密度夹在 $(1-\delta)c x^{1/p-1}$ 和 $(1+\delta)c x^{1/p-1}$ 之间，$c=\sin(\pi/p)/\pi>0$。积分后夹在相应的 $(1\mp\delta)pc\varepsilon^{1/p}$ 之间。令 $\delta\to0$ 得渐近。三份自由泊松对应 $p=4$，指数是 $1/4$，不是 $1/3$（密度本身的零端指数为 $-3/4$）。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

由右端无原子，闭区间的质量等于从 $K-\varepsilon$ 到 $K$ 的密度积分。令 $s=K-x$，则被积函数在小 $s>0$ 上等价于 $C\sqrt s$。与上一题相同的任意相对误差夹逼给 $\int_0^\varepsilon f_p(K-s)\,ds\sim C\int_0^\varepsilon\sqrt s\,ds=\frac23 C\varepsilon^{3/2}$。若 $K$ 处存在正原子，闭区间质量还需加上固定正原子质量，极限不趋零，上述渐近就会失败。故无原子的验证不能省略。

</div>
