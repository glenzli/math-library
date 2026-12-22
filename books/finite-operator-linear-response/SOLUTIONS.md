# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** $K(0)=\operatorname{diag}(2,1)$，故 $Z(0)=3$，$\rho(0)=\operatorname{diag}(2/3,1/3)$。由命题 1.3，两个对角元分别乘 $2$ 和 $1$，非对角元乘 $(2-1)/\log 2$。因此
$$
K'(0)=\begin{pmatrix}
6&\mathrm{i}/\log 2\\
-\mathrm{i}/\log 2&0
\end{pmatrix},\qquad Z'(0)=6.
$$
命题 1.6 中的修正项是 $(Z'(0)/Z(0))\rho(0)=2\rho(0)$，所以
$$
\rho'(0)=
\begin{pmatrix}
2/3&\mathrm{i}/(3\log 2)\\
-\mathrm{i}/(3\log 2)&-2/3
\end{pmatrix}.
$$
两个对角元相加为零。计算 $\operatorname{Tr}(C\rho'(0))$ 时，$\rho'(0)$ 的对角部分与 $C$ 相乘只产生非对角元，对迹没有贡献；非对角部分等于 $C/(3\log 2)$。由 $C^2=I_2$，得 $\chi_C=2/(3\log 2)$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 由命题 1.2，$L_A(B)$ 自伴。若 $L_A(B)=e^AB$，对右端取共轭转置便得到 $e^AB=Be^A$。在 $A$ 的标准正交特征基中，这意味着对每个 $i,j$，
$$
(e^{a_i}-e^{a_j})b_{ij}=0.
$$
实指数函数严格递增，所以 $a_i\ne a_j$ 时必有 $b_{ij}=0$。因此所有 $(a_i-a_j)b_{ij}$ 都为零，即 $AB=BA$。

反过来，若 $AB=BA$，非零的 $b_{ij}$ 只能出现在 $a_i=a_j$ 的位置。命题 1.3 在这些位置给出 $[L_A(B)]_{ij}=e^{a_i}b_{ij}=[e^AB]_{ij}$，其余位置两边都是零。故 $L_A(B)=e^AB$。

重特征值只要求 $B$ 不把对应的特征空间送到别的特征空间，并不要求 $B$ 在该空间任意选定的基中对角。例如 $A=0$ 为二阶零矩阵时，$B=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ 与 $A$ 交换，却不在标准基中对角。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 因为 $AC=CA$，$C$ 与 $A$ 的每个幂都交换，也与定义 1.1 给出的 $e^{uA}$ 交换，其中 $u$ 为任意实数。由命题 1.2 和迹的循环性，积分中有
$$
\operatorname{Tr}(C e^{(1-s)A}B e^{sA})
=\operatorname{Tr}(e^{sA}C e^{(1-s)A}B)
=\operatorname{Tr}(e^A CB).
$$
第二个等号使用了 $C e^{(1-s)A}=e^{(1-s)A}C$，没有移动 $B$。除以 $Z(0)$，再用命题 1.6，得到所求公式。

若 $Av=av$，则 $A(Cv)=C(Av)=aCv$，故 $C$ 保持 $A$ 的每个特征空间。$C$ 限制在每个这样的空间上仍自伴，可以在其中各取一组标准正交特征基；合起来就是所需的共同特征基。在这组基下，$\rho(0)=\operatorname{diag}(p_1,\ldots,p_n)$，于是
$$
\chi_C=\sum_{i=1}^n p_i c_i b_i
-\left(\sum_{i=1}^n p_i c_i\right)\left(\sum_{i=1}^n p_i b_i\right).
$$
左乘对角矩阵 $\rho(0)C$ 只给 $B$ 的各行乘上系数，随后取迹只读出对角元。这就是非对角元没有进入答案的原因。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 记 $\mu=\langle B\rangle_0$，它是实数。若 $\rho'(0)=0$，由命题 1.6 乘回 $Z(0)>0$，得到 $L_A(B)=\mu e^A$。取 $A$ 的标准正交特征基，按命题 1.3 逐项比较。右端非对角元为零，而每个 $m(a_i,a_j)>0$，所以 $b_{ij}=0$ 对所有 $i\ne j$ 成立，即使相应特征值重合也一样。对角元满足 $e^{a_i}b_{ii}=\mu e^{a_i}$，故所有 $b_{ii}$ 都等于 $\mu$。于是 $B=\mu I_n$。

反之，若 $B=bI_n$，例题 1.7 已证明 $\rho(t)$ 对所有 $t$ 都不变，所以 $\rho'(0)=0$。当 $n=1$ 时，每个自伴矩阵本来就是实标量矩阵，而且归一化态恒为 $[1]$，故两边的条件总是同时成立。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 在 $A$ 的标准正交特征基中写 $A=\operatorname{diag}(a_1,\ldots,a_n)$、$B=(b_{ij})$。令 $Z_0=\sum_i e^{a_i}$，$p_i=e^{a_i}/Z_0$，$\mu=\sum_i p_i b_{ii}=\langle B\rangle_0$。由自伴性，$b_{ji}=\overline{b_{ij}}$，且每个 $b_{ii}$ 都是实数。将命题 1.3 代入命题 1.6，迹中的乘积逐项给出
$$
\chi_B
=\frac{1}{Z_0}\sum_{i,j}m(a_j,a_i)|b_{ij}|^2-\mu^2
=\sum_i p_i(b_{ii}-\mu)^2
  +\frac{1}{Z_0}\sum_{i\ne j}m(a_j,a_i)|b_{ij}|^2 .
$$
第二个等号使用 $m(a_i,a_i)=e^{a_i}$、$\sum_i p_i=1$ 和 $\sum_i p_i b_{ii}=\mu$。所有权重都严格为正，故两部分均非负。若总和为零，第一部分要求每个 $b_{ii}=\mu$，第二部分要求每个非对角元为零，所以 $B=\mu I_n$。反过来，实标量矩阵使这两部分都为零，故等号成立。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** $A=aI$ 时 $\rho_A=I/n$。两段幂都是标量矩阵，所以 $\Omega_{\rho_A}(B)=B/n$。中心化为 $B^\circ=B-\operatorname{Tr}(B)I/n$，相应的密度微分与 Hessian 是
$$
D\rho_A[B]=\frac{B^\circ}{n},\qquad
D^2F(A)[B,C]=\frac1n\operatorname{Tr}(B^\circ C^\circ).
$$
给定迹零的 $U$，取 $B=nU$，其普通迹为零，也就自动 $\rho_A$-中心化，且其状态微分为 $U$。其他产生同一微分的矩阵正是 $nU+bI$。当 $n=1$ 时迹零方向只能是零，这些式子依然成立。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 先算 $\langle B\rangle_\rho=(1/2)-(1/4)=1/4$。对角部分在两种方差中的贡献相同，为
$$
\frac12\cdot1^2+\frac14\cdot(-1)^2-\left(\frac14\right)^2=\frac{11}{16}.
$$
位置 $2,3$ 的两个非对角元对应的是相同特征值 $1/4$，故两种方差都给这两个位置总贡献 $1/2$。位置 $1,2$ 的两个非对角元在 Hessian 中用对数平均，合计 $2(1/2-1/4)/\log2=1/(2\log2)$；通常方差用算术平均，合计 $1/2+1/4=3/4$。因此
$$
D^2F(A)[B,B]=\frac{19}{16}+\frac1{2\log2},\qquad
\operatorname{Tr}(\rho(B^\circ)^2)=\frac{31}{16}.
$$
删去 $1,2$ 之间的两项后，两者都剩 $19/16$。剩下的非对角元只在特征值 $1/4$ 的同一特征子空间内混合方向，所以矩阵现在与 $\rho$ 交换。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 按命题 2.2 除以对数平均。两对角位置分别除以 $2/3,1/3$，非对角位置除以 $1/(3\log2)$，故
$$
B=\begin{pmatrix}
3/2&3\mathrm i\log2\\-3\mathrm i\log2&-3
\end{pmatrix}.
$$
它满足 $\operatorname{Tr}(\rho B)=(2/3)(3/2)+(1/3)(-3)=0$，但普通迹为 $-3/2$。要改成通常的迹零，需加上 $(3/4)I$：
$$
B_{\mathrm{tr0}}=\begin{pmatrix}
9/4&3\mathrm i\log2\\-3\mathrm i\log2&-9/4
\end{pmatrix}.
$$
加标量不改变状态微分，故两者都产生 $U$。两种中心化分别用权重 $(2/3,1/3)$ 和等权 $(1/2,1/2)$，在这个例子里选出的代表不同。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 对 $0\le t\le1$，$\|A+tB\|\le(1-t)\|A\|+t\|A+B\|\le R$。因 $A+tB$ 自伴，特征值在 $[-R,R]$ 内，所以其 Gibbs 权重 $p_i$ 不小于 $e^{-R}/(ne^R)=e^{-2R}/n$。对数平均 $\ell(p_i,p_j)$ 是两权重的几何插值的积分，亦至少为 $e^{-2R}/n$。由式 (2.5)，
$$
D^2F(A+tB)[B,B]\ge \frac{e^{-2R}}n\,\|B-\langle B\rangle_{\rho_{A+tB}}I\|_{\mathrm{HS}}^2
\ge\frac{e^{-2R}}n\,\|B\|_{\mathrm{HS}}^2.
$$
最后一步用到 $\operatorname{Tr}B=0$：对任意实数 $b$，$\operatorname{Tr}(B-bI)^2=\operatorname{Tr}(B^2)+nb^2$。对 $g(t)=F(A+tB)$ 用积分余项，
$$
g(1)-g(0)-g'(0)=\int_0^1(1-t)g''(t)\,dt
\ge\frac{e^{-2R}}{2n}\|B\|_{\mathrm{HS}}^2.
$$
从 $g'(0)=DF(A)[B]$ 得所求。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 在自伴矩阵的实向量空间上，$\operatorname{Tr}(C_0\Omega_\rho(B_0))$ 是一个正定内积：由式 (2.5) 的谱权重表达式（不作中心化）可知它实、对称、正定。对 $B^\circ,C^\circ$ 用 Cauchy–Schwarz 不等式，得到所求界。等号恰在这两个中心化矩阵实线性相关时成立，包含一个为零的情形。这等价于两个方向在模去标量矩阵后线性相关。

题给两个矩阵都是纯非对角，已经 $\rho$-中心化。若 $p_1,p_2$ 是占据权重，两种自响应均为 $2\ell(p_1,p_2)>0$。交叉项的两个非对角贡献分别为 $-\mathrm i\,\ell(p_1,p_2)$ 和 $\mathrm i\,\ell(p_1,p_2)$，相加为零。每个方向都能读到自身的响应，却不必读到另一个方向的响应。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** $\sigma$ 是秩一正交投影，特征值为 $1,0$，故 $S(\sigma)=0$。它在 $\rho$ 的对角基里的两个对角元均为 $1/2$，所以
$$
D_{\mathrm{rel}}(\sigma\Vert\rho)
=-\tfrac12\log(2/3)-\tfrac12\log(1/3)
=\tfrac12\log(9/2).
$$
这里零特征值只在 $\operatorname{Tr}\sigma\log\sigma$ 中贡献 $0$，不需要把 $\log\sigma$ 定为一个矩阵。取 $A=\log\rho$，因 $\operatorname{Tr}e^A=1$，有 $F(A)=0$。候选的变分值为 $\operatorname{Tr}(\sigma A)+0=\frac12\log(2/3)+\frac12\log(1/3)$，与最大值的差正好是上面的相对熵。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 令 $\beta=\log((1-e)/e)$。在 $A=-\beta H$ 处，
$$
\rho_A=\frac{\operatorname{diag}(1,e^{-\beta})}{1+e^{-\beta}}
=\operatorname{diag}(1-e,e),
$$
所以 $\operatorname{Tr}(\rho_A H)=e$。对任何可行 $\sigma$，$\operatorname{Tr}(\sigma A)=-\beta e$ 都是同一个常数，故在可行类中最大化 $S(\sigma)$ 等价于最大化式 (3.2) 的目标。由全体密度矩阵上的唯一最大元结论，$\rho_A$ 已可行，因此也是约束问题的唯一最大元，无需预先把非对角候选排除。最大熵为 $-(1-e)\log(1-e)-e\log e$。

当 $e=0$ 或 $e=1$ 时，迹和能量条件已固定两个对角元为 $(1,0)$ 或 $(0,1)$。半正定性给 $|\sigma_{12}|^2\le\sigma_{11}\sigma_{22}=0$，于是各自只有一个可行态，都是熵为零的纯基态，不能由有限 $\beta$ 的 Gibbs 分布精确得到。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** $F(0)=\log2$、$F(tB)=\log(2\cosh t)$，且 $\operatorname{Tr}(\rho_0 B)=0$、$\operatorname{Tr}(\rho_{tB}B)=\tanh t$。因此先在 $0$ 点线性化、再在 $tB$ 点线性化，分别得到
$$
D_{\mathrm{rel}}(\rho_A\Vert\rho_{A+tB})=\log\cosh t,\qquad
D_{\mathrm{rel}}(\rho_{A+tB}\Vert\rho_A)=t\tanh t-\log\cosh t.
$$
由 $\cosh t=1+t^2/2+t^4/24+O(t^6)$ 得 $\log\cosh t=t^2/2-t^4/12+O(t^6)$，由 $\sinh t/\cosh t=t-t^3/3+O(t^5)$ 得逆序为 $t^2/2-t^4/4+O(t^6)$。二者的二阶项都为 $t^2/2$，与均匀态下 $D^2F(A)[B,B]=\operatorname{Tr}(B^2)/2=1$ 一致。相同的二阶响应并不要求相对熵在有限位移下对称。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 对 $A_t=\operatorname{diag}(t,0)$，
$$
\operatorname{Tr}(\sigma A_t)-F(A_t)=t-\log(e^t+1)
=-\log(1+e^{-t})\ \longrightarrow\ 0
$$
（$t\to+\infty$）。因为 $\sigma$ 的熵为零，式 (3.3) 的上确界确为 $0$。若某个有限 $A$ 能达到它，式 (3.2) 的等号判定就会要求 $\sigma=\rho_A$，但前者秩一、后者正定，矛盾。式 (3.2) 是固定 $A$ 对 $\sigma$ 最大化，最大元 $\rho_A$ 正定；式 (3.3) 则固定边界态 $\sigma$ 对 $A$ 取上确界。两个可变对象不同，故“这一边总能取到”和“另一边可能取不到”完全相容。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** $U$ 迹零且 $\rho\succ0$，所以对足够小的 $|t|$，$\rho+tU$ 仍是正定状态。由定义 3.1 和式 (3.6)，
$$
D_{\mathrm{rel}}(\rho+tU\Vert\rho)
=G(\rho+tU)-G(\rho)-t\,\operatorname{Tr}(U\log\rho)
=G(\rho+tU)-G(\rho)-t\,DG(\rho)[U].
$$
对 $t$ 作二阶 Taylor 展开。$J_\rho$ 随正定基点连续，故余项为 $o(t^2)$，平方项为 $\frac12t^2D^2G(\rho)[U,U]=\frac12t^2\operatorname{Tr}(U J_\rho(U))$。若 $U=D\rho_A[B]$，由推论 3.7，此二阶系数中的配对等于 $D^2F(A)[B,B]$，和式 (3.5) 的结果一致。这里比较的是共享的一阶方向所决定的二阶系数，既不要求两条状态曲线重合，也不要求相对熵在有限位移下对称。

</div>
