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


## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** $Z$ 在能量基中对角，而式 (4.3) 的等能级项都为零，所以 $K_{ZX}=0$，一阶响应消失。记 $m=p_0-p_1=\tanh(\beta\Delta/2)$，$\Omega_\epsilon=\sqrt{\Delta^2/4+\epsilon^2}$。去掉不改变状态的标量 $\Delta I/2$ 后，Hamiltonian 是 $-\Delta Z/2-\epsilon X$，其平方是 $\Omega_\epsilon^2 I$，因为 $ZX+XZ=0$。将指数的偶次、奇次项分开，得到两态互相跃迁的概率
$$
q_\epsilon(t)=\frac{\epsilon^2}{\Omega_\epsilon^2}\sin^2(\Omega_\epsilon t).
$$
初态是概率为 $p_0,p_1$ 的混合；演化后两态的概率差是 $(p_0-p_1)(1-2q_\epsilon(t))$，也就是 $Z$ 的平均。因此
$$
\langle Z\rangle_{\epsilon,t}
=m\left(1-\frac{2\epsilon^2}{\Omega_\epsilon^2}\sin^2(\Omega_\epsilon t)\right)
=m-\frac{8m}{\Delta^2}\sin^2(\Delta t/2)\,\epsilon^2+O(\epsilon^4)
$$
（固定 $t$）。这给出了线性核为零、但在大部分时刻二阶响应并不为零的例子。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 在 (4.3) 中取 $A=Y,B=X$，正能级差处 $Y_{01}X_{10}=-\mathrm{i}$，负能级差处的乘积为 $\mathrm{i}$。两个概率差分别为 $m,-m$，故
$$
K_{YX}(u)=2m\cos(\Delta u),\qquad K_{XY}(u)=-2m\cos(\Delta u)\quad(u\ge 0).
$$
后一个等式来自两个非对角乘积都换了符号。若以常力驱动 $X$，将 $K_{YX}$ 积分到 $t$，得到 $Y$ 的一阶响应 $2m\sin(\Delta t)/\Delta$，初始斜率为 $2m$。自响应 $2m(1-\cos(\Delta t))/\Delta$ 的初始斜率则为零，因为自响应核在 $u=0$ 为零，而这里 $X,Y$ 的交换子在初态上有非零期望。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** 三个能级的热权重比为 $1:1/2:1/4$，故 $p_0=4/7,\ p_1=2/7,\ p_2=1/7$。从 $0$ 到 $1$ 和从 $1$ 到 $2$ 的能级差同为 $\Delta$，两项在这条线上的权重分别是 $(p_0-p_1)\cdot1=2/7$ 和 $(p_1-p_2)\cdot4=4/7$。$0$ 到 $2$ 的能级差是 $2\Delta$，但对应矩阵元为零。于是
$$
K_{BB}(u)=\frac{12}{7}\sin(\Delta u),\qquad
\chi_{BB}(z)=\frac67\left(\frac1{\Delta-z}+\frac1{\Delta+z}\right).
$$
改动 $2\mathrm{i}$ 的相位但保持模不改，两条跃迁的 $|B_{jk}|^2$ 都不变，自响应也不变。这里将两项**权重**相加，不是将复矩阵元先相加再取模平方。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** 由解出的原函数 $\arctan((\omega-d)/\eta)$，正中心的 Lorentz 形峰从 $0$ 到 $\infty$ 的面积是 $\pi/2+\arctan(d/\eta)$；对负中心则为 $\pi/2-\arctan(d/\eta)$。相减再按 $g_d$ 求和，即得题中的 $2\sum_{d>0}g_d\arctan(d/\eta)$，其极限是 $\pi\sum_{d>0}g_d$。另一方面，在 $\omega=d_*$ 将 (4.7) 再乘 $\eta$，只有正中心恰为 $d_*$ 的项分母是 $\eta^2$，它给出 $g_{d_*}$；其余项分母在极限非零，所以消失。峰高量级为 $1/\eta$ 不表示积分发散。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** 只需投影到 $d=\Delta$，其权为 $m=\tanh(\beta\Delta/2)$。在整周期区间内，
$$
\int_0^T f_1(t)e^{\mathrm{i}\Delta t}\,dt
=\int_0^T\frac{e^{2\mathrm{i}\Delta t}-1}{2\mathrm{i}}\,dt
=\frac{\mathrm{i}T}{2},\qquad
\int_0^T f_2(t)e^{\mathrm{i}\Delta t}\,dt
=\int_0^T\frac{e^{3\mathrm{i}\Delta t}-e^{-\mathrm{i}\Delta t}}{2\mathrm{i}}\,dt=0.
$$
代入 (4.9)，第一种的二阶系数为 $\Delta m T^2/4=\pi^2 m/\Delta$，第二种为零。对第二种只能得到本章的 $0\le W_\epsilon=O(|\epsilon|^3)$，并没有消掉所有可能的更高阶项，不能据此断言有限强度下严格零做功。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 写 $Z=\operatorname{diag}(1,-1)$、$m=\langle Z\rangle=\tanh(\beta\Delta/2)$。$B^\circ=Z-mI$ 仍然对角，全部谱权集中在零点；$Z^2=I$，故 $S_B=(1-m^2)\delta_0$。动力学不能重排概率，$\chi^{\mathrm{dyn}}_{BB}=0$；由 (5.3) 得 $\chi^{\mathrm{eq}}_{BB}=\beta(1-m^2)$。直接计算时，$H-hB$ 的两个能量的差为 $\Delta+2h$，因为 $-hbI$ 在两能量中相消。因此在新 Gibbs 态里 $B$ 的平均是
$$
b+\tanh(\beta\Delta/2+\beta h).
$$
在 $h=0$ 微分得到 $\beta(1-m^2)$，与 $b$ 无关。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 写 $p=1/(2+e^{-\beta\Delta})$ 为两个零能级各自的概率，$p_{\mathrm{exc}}=e^{-\beta\Delta}p$，则 $\langle B\rangle=0$。两个零能级相互之间的矩阵元为 $u$，虽是非对角元，仍给出两份零频权重 $p u^2$，所以 $S_B(\{0\})=2pu^2$。跨越 $\Delta$ 的矩阵元为 $v$，其正频差权为 $(p-p_{\mathrm{exc}})v^2$，得到
$$
\chi^{\mathrm{dyn}}_{BB}=\frac{2(p-p_{\mathrm{exc}})v^2}{\Delta},\qquad
\chi^{\mathrm{eq}}_{BB}-\chi^{\mathrm{dyn}}_{BB}=2\beta pu^2.
$$
换到零能级的和、差基，原来的零能级块对角化为 $u,-u$，故两份零频平方权和不变。从新基到上能级的耦合分别为 $v/\sqrt2$、$-v/\sqrt2$，总模平方仍为 $v^2$。由此在新基里也能读出相同的三个量。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 对角的 $Z$ 部分都不进入 (4.3)，使用练习 4.2 的结果 $K_{XY}(u)=-2m\cos(\Delta u)$，$m=\tanh(\beta\Delta/2)$，直接积分得
$$
\chi_{AB}(\mathrm{i}\eta)=-\frac{2m\eta}{\eta^2+\Delta^2},\qquad
\chi^{\mathrm{dyn}}_{AB}=0.
$$
两个中心化的保留块分别是 $A_\parallel=a(Z-mI)$、$B_\parallel=b(Z-mI)$，于是由 (5.3) 得 $\chi^{\mathrm{eq}}_{AB}=\beta ab(1-m^2)$。例如 $a=1,b=-1$ 时两种响应的差严格为负；自响应差为非负，并不意味着交叉配对逐项非负。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 热权重为 $p_0=8/13,\ p_1=4/13,\ p_2=1/13$。每个共轭对给一正一负两点，$B^\circ=B$，忽略的矩阵元没有贡献，故
$$
\begin{aligned}
S_B&=\tfrac1{13}\bigl(8\delta_\Delta+4\delta_{-\Delta}
+32\delta_{3\Delta}+4\delta_{-3\Delta}\bigr),\\
D_B&=\tfrac{\pi}{13}\bigl(4(\delta_\Delta-\delta_{-\Delta})
+28(\delta_{3\Delta}-\delta_{-3\Delta})\bigr).
\end{aligned}
$$
负频与正频的权重比先是 $1/2$，再是 $1/8$，正合两条线的详细平衡。由 (5.10) 乘各正频点质量以 $2/(\pi\omega)$，得到 $\chi^{\mathrm{dyn}}_{BB}=8/(13\Delta)+56/(39\Delta)=80/(39\Delta)$。所有能级都不同且 $B$ 无对角元，所以 $B_\parallel=0$，此值也等于等温自响应。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 将 (5.11) 改写为
$$
\chi_{BB,g}(\mathrm{i}\eta)
=\frac{2\tanh(\beta g/2)}{g}
 \frac{1}{1+(\eta/g)^2}.
$$
第一因子趋于 $\beta$，所以 $r<+\infty$ 时结果是 $\beta/(1+r^2)$，$r=+\infty$ 时是零。特别地 $\eta=g^2$ 与 $\eta=\sqrt g$ 都让两参数同时趋零，却分别让响应趋于 $\beta$ 和零。有限能隙处的零频读数保持一致的范围依赖这个能隙，不能在能隙消失时仍用一个与其无关的零频近似。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**解 6.1。** 相乘得
$$
[H,B]=\begin{pmatrix}0&-\Delta\\\Delta&0\end{pmatrix},
\qquad
[B,[H,B]]=2\Delta\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$
其 Gibbs 平均为 $2\Delta(p_0-p_1)=2\Delta\tanh(\beta\Delta/2)$。正频只有 $d=\Delta$，第四章的权重 $g_\Delta=p_0-p_1$，故 $M_1=2\Delta g_\Delta$，完全一致。若交换外层括号里的两项，读数会错误地变号。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**解 6.2。** 按定义 $S=2(1+1/4)=5/2$，$P=2(1+1)=4$，$Q=2(1+4)=10$。式（6.2）给 $F(2)=2/3+2/6=1$；式（6.4）的下界为 $4/(2+10/4)=8/9$，上界为 $(5/2)4/(4+2(5/2))=10/9$。单根频率取 $d_*=\sqrt{P/S}=\sqrt{8/5}$，权重 $g_*=Sd_*/2$。这样 $2g_*/d_*=S$、$2d_*g_*=P$，而 $Q_*=P d_*^2=32/5<10$。这两份谱在零点与最高频的首项相配，但下一阶高频项已可区分它们。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**解 6.3。** 直接从式（6.3）有
$$
x^2(M_1/x-F(x))=M_3-x^2R(x),\qquad
0\le M_3-x^2(M_1/x-F(x))\le M_5/x .
$$
右端趋零。也可逐线核对：$x^2(2dg_d/x-2dg_d/(x+d^2))=2g_d d^3\,x/(x+d^2)$，每一项从下方趋向三阶矩的对应权重。高频余项的正性不是由抵消猜出来的。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**解 6.4。** 若 $C$ 与 $H$ 交换，在能量特征基中 $(E_j-E_\ell)C_{j\ell}=0$，所以跨能隙的 $B$ 矩阵元保持原样。正谱权、正频矩及 $F$ 都不变。练习 6.1 中 $B$ 只有跨能级的矩阵元，初始的 $B_\parallel$ 为零，故初始的等温零频值等于动力学零频值。加 $H$ 后，中心化保留块变为 $H-\langle H\rangle I$，根据（5.3）额外增加 $\beta\operatorname{Var}_\rho(H)=\beta p_0p_1\Delta^2>0$。因此等温零频值增大，但整条动力学曲线没变。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**解 6.5。** 可取 $(d,g)=(1,1)$ 与 $(2,1/2)$。两者的 $M_1=2dg=2$，但 $M_{-1}=2g/d$ 分别为 $2$ 与 $1/2$。实际有限模型中，每个给定 $d,\beta>0$ 可用两能级 $0,d$，并选 $B$ 的非对角模平方为 $g/(p_0-p_1)$ 来实现该线权。由（6.1）和（6.3），两条响应的初始右斜率都为 $2$，高虚频首项都为 $2/\eta^2$；动力学零频值则分别为 $2$ 与 $1/2$。因此初始增长相同不保证静态响应相同。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**解 7.1。** 对 $L_\eta(s-d)/(\pi(s-z))$，向下半平面闭合，半圆弧积分趋零，且 $z$ 在上半平面，唯一被围的是 $d-i\eta$。$L_\eta(s-d)/\pi$ 在该点的留数为 $-1/(2\pi i)$，再乘 $1/(d-i\eta-z)$。闭合方向是顺时针，乘 $-2\pi i$ 后得到 $1/(d-z-i\eta)$。在 $x=d$，主值被积函数以 $s-d$ 为变量是偶核除以奇变量，故关于该点对称抵消；无穷远绝对可积，主值确为零。这也等于相应解析函数在中心 $x=d$ 处的实部。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**解 7.2。** 权重 $g$ 抵消后，面积比例 $q=2\arctan(d/\eta)/\pi$。因 $0<q<1$，故
$$
\frac{\eta}{d}=\frac{1}{\tan(\pi q/2)} .
$$
令 $q=1/2$，$\tan(\pi/4)=1$，得到 $\eta=d$。比例越接近一，所需的人工展宽就越小。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**解 7.3。** 对一对中心 $\pm d$ 的峰，
$$
L_\eta(s-d)-L_\eta(s+d)
=\frac{4\eta s d}{((s-d)^2+\eta^2)((s+d)^2+\eta^2)} .
$$
乘以 $s^3$ 令 $s\to+\infty$，极限为 $4\eta d$，故相加后极限为 $4\eta\sum_d d g_d>0$。于是对充分大的 $s$，$s^2A_\eta(s)$ 至少为某个正数乘 $1/s$，积分发散。固定的 $\eta>0$ 给每对峰留下可量化的长尾；但未展宽谱是有界支撑的有限点质量之和，其正频二阶矩有限。这说明不能只凭弱收敛就在积分号下带入无界的权重 $s^2$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**解 7.4。** 式（7.3）令 $z=x+i\tau$ 并取虚部，得到
$$
A_{\eta+\tau}(x)=\frac1\pi\int A_\eta(s)\frac{\tau}{(s-x)^2+\tau^2}\,ds
=(P_\tau*A_\eta)(x).
$$
对任一原始谱线，滞后时间 $t$ 中的第一份展宽相当于乘 $e^{-\eta t}$，第二份还要乘 $e^{-\tau t}$，两者的乘积正是 $e^{-(\eta+\tau)t}$。也就是两个虚部平移连续相加，并不将每条线的宽度相乘。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**解 7.5。** 有 $\chi(i)=2(1/3)/(1+1)+2\cdot2(1/2)/(4+1)=11/15$，$M_1=2(1/3+2(1/2))=8/3$。由（7.4），
$$
\int_0^\infty A_1(s)s^{-1}\,ds=\frac{11\pi}{30},
\qquad
\int_0^\infty s A_1(s)\,ds=\frac{4\pi}3 .
$$
无展宽的动力学零频值则为 $M_{-1}=2(1/3+(1/2)/2)=7/6$。不能据此断定等温值也为 $7/6$：这些读数全由非零频谱权决定，而等温响应还可能有第五章（5.3）中的正的同能级块贡献。比如加入与 $H$ 交换的 $C$，保持非零频读数不变，却一般会改变这份同能级贡献。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** Gibbs 权为 $p_0=2/3,p_1=1/3$，且 $B$ 的均值与同能级块都为零。非零条目给
$$
C_B(\tau)=\frac23e^{-\tau}+\frac13e^\tau,\qquad
\widetilde C_n=\frac{2}{3(1+\nu_n^2)},\qquad
\nu_n=\frac{2\pi n}{\log2}.
$$
两个指数的分母在积分后相加时都带相同的概率差 $1/3$。零系数为 $2/3$；因 $V_\parallel=0$，正好等于 $F(0)=\chi^{\mathrm{dyn}}_{BB}$，没有额外项。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** $\langle H\rangle=1/3$、$\langle H^2\rangle=1/3$，故中心化方差为 $1/3-(1/3)^2=2/9$。由于 $H^\circ$ 与 $H$ 交换，虚时共轭保持它不变，$C_B(\tau)\equiv2/9$。所以 $\widetilde C_0=2\log2/9$、$\widetilde C_n=0$（$n\ne0$）。所有方差都属于同能级块，没有可被因果响应读出的正频跃迁。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** $D^\circ$ 仍与 $H$ 交换，所以它只有同能级块。展开新相关，跨能级的 $B^\circ$ 乘 $D^\circ$ 后仍没有同能级对角块，取带 $\rho$ 的迹为零。因此
$$
C_{B+D}(\tau)-C_B(\tau)
=2\operatorname{Tr}(\rho B_\parallel D^\circ)
 +\operatorname{Tr}(\rho(D^\circ)^2).
$$
两个交叉项相等，是因为 $\rho$ 在每个同能级块上为标量，迹可循环。整个增量与 $\tau$ 无关，所以只可能改变 $n=0$ 的积分；非零虚频系数逐个不变。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 第一次分部积分的端点项为零，因为 $C_B(\beta)=C_B(0)$ 且 $e^{i\nu_n\beta}=1$。第二次不再能去掉端点：
$$
\nu_n^2\widetilde C_n=C_B'(\beta-)-C_B'(0+)
-\int_0^\beta e^{i\nu_n\tau}C_B''(\tau)\,d\tau.
$$
有限能级的指数和给出 $C_B''\in L^1(0,\beta)$，Riemann–Lebesgue 引理使末项随 $|n|\to\infty$ 趋零。由两边接缝导数分别为 $+M_1/2$、$-M_1/2$，得到极限 $M_1$。若所有谱权为零，两边接缝导数也同为零。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 三个概率依次为 $1/2,1/4,1/4$，$B$ 的均值为零。条目 $(1,2),(2,1)$ 跨越能隙 $1$，贡献 $(1/2)e^{-\tau}+(1/4)e^\tau$；条目 $(2,3),(3,2)$ 在同能级内，贡献常数 $1/2$，故
$$
C_B(\tau)=\tfrac12e^{-\tau}+\tfrac14e^\tau+\tfrac12 .
$$
正频权重 $g_1=1/2-1/4=1/4$，故 $\chi^{\mathrm{dyn}}_{BB}=F(0)=1/2$，而 $\widetilde C_0=1/2+(\log2)/2$。后一组条目没有出现在正频吸收中，却进入了虚时相关的零模，恰好给出二者的差。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 由 $a/(1+\lambda)=3/4$、$a/(5+\lambda)=3/8$，两式相除得 $(5+\lambda)/(1+\lambda)=2$，故 $\lambda=3$，再得 $a=3$。还原为频率与谱权时，$d=\sqrt3$、$g_d=a/(2d)=\sqrt3/2$；$\lambda$ 是频率平方，不是频率本身。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 逐个乘 $x+j$ 并令 $x\to-j$，四个留数为 $-4,30,-60,35$。因此取
$$
F_+(x)=\frac{30}{x+2}+\frac{35}{x+4},\qquad
F_-(x)=\frac4{x+1}+\frac{60}{x+3}.
$$
它们都具有两个不同的正 $\lambda$ 和正权重，且 $F_+-F_-=R$（留数相同并同在无穷处趋零）。在 $x=1,2,3$ 上差为零，极点和权重却明显不同。这给出了 $m=2$ 情况下，不能把保证唯一所需的四个点一般地减为三个的例子。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 写
$$
C=\begin{pmatrix}1/2&1/5\\1/3&1/6\end{pmatrix}.
$$
这里两条 $a_j$ 都是 $1$，故 $L=CC^{\mathsf T}$。$C$ 的行列式为 $1/12-1/15=1/60$，所以 $\det L=1/3600$。矩阵秩为 $2$，而每条线至多贡献一份秩，故单靠这个矩阵能保证 $r\ge2$，不能排除更多谱线；若另有 $r\le2$ 的先验，就能认定恰有两条。题面给出的 $F$ 本身当然也能直接数出两条，问题是区分公式透露的信息与矩阵透露的信息。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 因 $t=x+2\ge2$ 且 $\epsilon\le1$，式 (9.3) 给
$$
0<F_\epsilon(x)-F_0(x)
\le \frac{4\epsilon^2}{2(4-\epsilon^2)}
\le\frac23\,\epsilon^2 .
$$
取 $0<\epsilon\le \min(1,\sqrt{3\delta})$，则这项差至多为 $2\delta$，对每个采样点报告两份模型预测的中点。它与任一预测相差至多 $\delta$，故同一数据可由一条谱线或两条谱线加允许误差产生。即使算法完全准确，也没有足够信息保证选对谱线数。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 对每一项作差并除以 $y_j-x_i$，得到 $L=A_x\,\operatorname{diag}(a_\ell) A_y^{\mathsf T}$，其中 $(A_x)_{i\ell}=1/(x_i+\lambda_\ell)$，而 $A_y$ 类似。每组都有至少 $r$ 个互异点，所以第 9.2 节的通分和多项式根数论证给出两矩阵都满列秩。$A_y^{\mathsf T}$ 满射到 $\mathbb R^r$，对角权重可逆，$A_x$ 再单射，故乘积的秩为 $r$。两组点不重叠，所有除数 $y_j-x_i$ 都非零，整个构造未取导数。

</div>
