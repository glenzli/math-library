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
