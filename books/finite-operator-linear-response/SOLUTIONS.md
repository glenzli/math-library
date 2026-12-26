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


## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** $\rho$ 的较小特征值为 $\lambda_-=(1-\sqrt{(2p-1)^2+4|c|^2})/2$。最低可达能量是 $\Delta\lambda_-$，初始能量是 $\Delta(1-p)$，所以最大的抽功为
$$
\frac{\Delta}{2}\big(1-2p+\sqrt{(2p-1)^2+4|c|^2}\big).
$$
它为零当且仅当 $c=0$ 且 $2p-1\ge0$：有 $c\ne0$ 时根号严格超过 $|2p-1|$；而 $c=0$ 时直接看绝对值。这也对应能量基上没有相干，且低能级权重不少于高能级。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 两个能隙都是一，权重比分别为 $(1/2)/(1/3)=3/2$ 和 $(1/3)/(1/6)=2$，故斜率为 $\log(3/2),\log2$。有 $3>2$，且 $3\log(3/2)<2\log2$，因为 $(3/2)^3=27/8<4$。因此定理证明中的两个条件同时成立。前一组五份都取能级一，后一组三份取零、两份取二，能差为一，抽出的功为 $1/243-1/288=5/7776$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** $N\le3$ 时，所有正概率乘积向量的能量是 $j\in\{0,\ldots,N\}$，其单个权重为 $(3/4)^{N-j}(1/4)^j$，随 $j$ 下降。任何零概率乘积向量至少有一份取第三态，能量至少为 $3\ge N$。这两组间也没有按能级的严格逆序，所以由推论 10.2，至多三份仍被动。四份时交换能量 $4$、权重 $(1/4)^4$ 的四个第一激发态乘积，以及能量 $3$、权重零的一个第三态加三个基态，得到抽功 $1/256>0$。故最少是四份。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 两个零能级权重 $1/2,3/10$ 都不小于能量一的 $1/5$，所以单份被动。但两个零能级的权重不相同，且有正权重的激发态；这不是完全被动的两种形式中的任何一种。显式地，五份中取三个能量一和两个权重 $1/2$ 的零能态，能量三、权重 $(1/5)^3(1/2)^2=1/500$。另一向量取两个能量一和三个权重 $3/10$ 的零能态，能量二、权重 $(1/5)^2(3/10)^3=27/25000$。因 $1/500=50/25000$ 较大，两者交换抽出功 $23/25000$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 由 $\log\rho=-\beta H-\log Z$ 及酉共轭保持熵，$D_{\mathrm{rel}}(U\rho U^*\Vert\rho)=\beta W(U;\rho,H)$。$\beta>0$ 时由引理 3.2，零功等价于 $U\rho U^*=\rho$，进而与 $U$ 和 $\log\rho$ 交换等价；这正是与 $H$ 交换。当 $\beta=0$ 时 $\rho=I/d$，每个 $U$ 都保持该态，所以每个 $U$ 都给零功，不能据此推断与 $H$ 交换。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 终点的能量是原能级统一平移 $c$，且酉矩阵不混合原来不同的能级。所以正向功恒等于 $c$，逆向功恒等于 $-c$。$Z_1=e^{-\beta c}Z_0$ 给 $\Delta\mathcal F=c$。由此 $M_{\rm F}(s)=e^{-sc}$、$M_{\rm R}(s)=e^{sc}$，且 $e^{-\beta c}M_{\rm R}(\beta-s)=e^{-sc}$。迹公式中 $U$ 与 $H_0$ 交换，使乘积的迹等于 $e^{-sc}\operatorname{Tr}\rho_0=e^{-sc}$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 初态概率是 $2/3,1/3$，所以功 $+\Delta,0,-\Delta$ 的概率依次为 $1/6,3/4,1/12$。均值 $(1/6-1/12)\Delta=\Delta/12$，二阶原点矩 $(1/6+1/12)\Delta^2=\Delta^2/4$，方差为 $35\Delta^2/144$。指数平均为 $(1/6)/2+3/4+2(1/12)=1$，与循环过程 $\Delta\mathcal F=0$ 相符。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 按坐标分别有交叠 $(E_i,E'_j)=(0,0),(0,1),(2,1)$，每个交叠的 $G_{ij}=1$，剩余的 $(2,0)$ 无交叠。$Z_0=2+1/4=9/4$、$Z_1=1+2(1/2)=2$。所以正向三项概率依次是 $4/9,4/9,1/9$，功依次为 $0,1,-1$。逆向以读数次序 $(0,0),(1,0),(1,2)$ 的概率依次是 $1/2,1/4,1/4$，功为 $0,-1,1$。正向指数平均为 $4/9+(1/2)(4/9)+2(1/9)=8/9=Z_1/Z_0$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 四个跃迁的条件概率都为 $1/2$，初始热权重都严格为正，因此测量功的支撑为 $\{0,-\Delta,+\Delta\}$。另一方面
$$
U^*H_1U-H_0=\frac{\Delta}{2}
 \begin{pmatrix}1&-1\\-1&-1\end{pmatrix},
$$
平方等于 $(\Delta^2/2)I$，迹为零，所以谱为 $\{-\Delta/\sqrt2,+\Delta/\sqrt2\}$。对这个差算符作一次投影测量只能得到其谱上的值，无法给出两次能量差的分布。并且 $H_0$ 与 $U^*H_1U$ 在此不交换，不能拥有一份共同投影测量使两个能量都成为其锐利的边缘量：若有，两个能量的谱投影会是同一组投影的若干和，从而必须互相交换。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 命题 11.2 给平均功达到下界当且仅当 $U\rho_0U^*=\rho_1$。两边取矩阵对数，用 $\log(U\rho_0U^*)=U(\log\rho_0)U^*$，得到
$$
-\beta UH_0U^*-\log Z_0 I=-\beta H_1-\log Z_1 I,
$$
等价于 $H_1=UH_0U^*+\Delta\mathcal F I$。反过来若此关系成立，则 $U$ 将每个初始能级子空间送到能值多出 $\Delta\mathcal F$ 的末态子空间。故只有能差为 $\Delta\mathcal F$ 的两次测量对有非零概率，功恒是此常数。最后，若功恒为常数 $c$，（11.2）要求 $e^{-\beta c}=e^{-\beta\Delta\mathcal F}$，所以 $c=\Delta\mathcal F$，平均同样达到下界。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 对换一定发生，两个标签按 $+\Delta,-\Delta$ 排列时 $P=(2/3,1/3)$、$Q=(1/3,2/3)$，因为逆向也是对换，反号把两个概率交换。相对熵为 $(2/3)\log 2+(1/3)\log(1/2)=\tfrac13\log2$。若只记 $|W|=\Delta$，两边边缘相同，保留的相对熵为零；正负方向的区别全部落在 (12.2) 的条件项。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 正向按 $+\Delta,0,-\Delta$ 排列为 $(1/3,1/2,1/6)$，逆向反号为 $(1/6,1/2,1/3)$。二元边缘分别是 $(1/3,2/3)$、$(1/6,5/6)$，相对熵为 $\tfrac13\log2+\tfrac23\log(4/5)$，小于粗化之前的 $\tfrac16\log2$，因为非正标签合并了两个不同的功。循环的 $\Delta\mathcal F=0$，所以非正标签有效功为 $\beta^{-1}\log(4/5)$，严格介于 $-\Delta$ 与零之间。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 给定标签下，$e^{\beta(W-\Delta\mathcal F)}$ 夹在 $e^{\beta(u-\Delta\mathcal F)}$ 与 $e^{\beta(v-\Delta\mathcal F)}$，故其 $Q$ 条件均值 $r$ 亦然。取自然对数并移项得到
$$
u-\beta^{-1}\log r\le\Delta\mathcal F\le v-\beta^{-1}\log r .
$$
每个标签都给一个同类区间，真正的自由能差必须落在它们的交中。若用精确概率得到的这些区间没有公共点，便与「同一记录规则加精确正逆关系」的假设不相容。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 指数 $e^{-\beta w}$ 对 $w$ 严格凸，故 $e^{-\beta\overline w(y)}\le\mathbb E_P[e^{-\beta W}\mid y]$。乘以标签概率求和，得到新的指数平均不超过 $e^{-\beta\Delta\mathcal F}$。乘负数 $-\beta^{-1}$ 取对数会反转方向，因此估出的自由能差不小于真值。等号须每个正概率标签在条件分布下的功为常数；只要有一个标签混合不同功，就严格偏大，不是增加样本数能解决的问题。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 概率比依次为 $1/2,1,7/2$，严格递增，符合 (12.1) 的排序。定理 12.2 只需比较两个非平凡阈值。单列最小功的二元相对熵为 $\frac14\log(1/2)+\frac34\log(3/2)\approx0.131$；单列最大功的二元相对熵为 $\frac7{20}\log(7/2)+\frac{13}{20}\log(13/18)\approx0.227$。恒输出的相对熵是零，因此最优规则可取「是否为最大功」，并非每一个非平凡二元合并都同样好。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 令 $\delta=1$，两个逻辑指数为 $-\beta$ 与 $\beta$。逻辑函数满足 $\sigma(-x)+\sigma(x)=1$，所以左边之和恰为一，等于正向样本数。由唯一性 $\widehat\delta_2=1$。交换标签不改正向样本数也不改功值列表，方程不变，因此估计不变。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 设 $L=\log(\pi/(1-\pi))$，两个逻辑指数是 $u_j=L+\beta(w_j-\delta)$。两逻辑值之和等于一，等价于 $\sigma(u_1)=\sigma(-u_2)$，由严格单调性等价于 $u_1=-u_2$。解得
$$
\widehat\delta_2=\frac{w_1+w_2}{2}+\frac{1}{\beta}\log\frac{\pi}{1-\pi}.
$$
两标签都出现，因此这是唯一解；不对称的方向选择先验会平移条件曲线的截距。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** $P$ 的两个概率为 $2/3,1/3$，$Q$ 刚好反过来，故平衡混合的 $M=(1/2,1/2)$。两点的条件正向概率是 $2/3,1/3$，两处的 $p(1-p)$ 都是 $2/9$，所以 $\mathcal I=2\beta^2/9$，是上界 $\beta^2/4$ 的 $8/9$。有正的重叠所以信息不为零，但方向和功值不独立，所以未达到上界。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 将 $4PQ=(P+Q)^2-(P-Q)^2$ 代入 (13.3)，得到
$$
\mathcal I=\frac{\beta^2}{4}
\left(1-\frac12\sum_w\frac{(P(w)-Q(w))^2}{P(w)+Q(w)}\right).
$$
记和为 $S$，由 $|P-Q|\le P+Q$ 得 $S\le\sum|P-Q|=2d_{\rm TV}$；由 Cauchy–Schwarz，
$$
\bigl(\sum |P-Q|\bigr)^2\le\bigl(\sum (P+Q)\bigr) S=2S,
$$
所以 $S\ge2d_{\rm TV}^2$。代入上面的减法式，即得到所求的两个方向。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 逻辑指数只通过 $w_j-\delta$ 看功值和自由能差，把每个 $w_j$ 加 $h$、同时将 $\delta$ 加 $h$，所有指数不变。既然两方向都出现且解唯一，新估计就是 $\widehat\delta_n+h$。若完全只有正向标签，右侧是 $n$，而任意有限 $\delta$ 都使每个逻辑概率严格小于一，所以左侧严格小于 $n$。无论功值统一平移多少，都无法取得有限解；只有 $\delta\to-\infty$ 才逼近相等。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 由式（14.1），$L_{ii}=x_i/p_i$、其他矩阵元为零，$\mathcal I_\rho(X)=\sum_i x_i^2/p_i$。坐标测量已经取到等号。写坐标分数 $s_i=x_i/p_i$，对一桶 $B$，其概率为 $P_B=\sum_{i\in B}p_i$，桶的导数为 $\sum_{i\in B}x_i$，故桶的分数是 $s_i$ 在该桶的条件平均 $\bar s_B$。原信息减合并后信息等于
$$
\sum_B\sum_{i\in B}p_i s_i^2-\sum_B P_B\bar s_B^2
=\sum_B P_B\operatorname{Var}(s_i\mid i\in B).
$$
因为每个坐标概率均为正，无损恰当每桶内所有分数相同。即使概率不等，只要它们在参数点处的相对变化率一样，合并也不丢掉一阶信息。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** $\rho$ 的两个特征值是 $p_\pm=(1\pm r)/2$。对角切向量为 $b/2,-b/2$，两个非对角元为 $a/2$，故
$$
L=\begin{pmatrix}b/(1+r)&a\\a&-b/(1-r)\end{pmatrix}
=a\sigma_x+\frac{b}{1-r^2}\sigma_z-\frac{br}{1-r^2}I.
$$
按式（14.1）求和得到 $\mathcal I=a^2+b^2/(1-r^2)$。测 $\sigma_x$ 的两概率都是 $1/2$，导数是 $\pm a/2$，故信息为 $a^2$。测 $\sigma_z$ 的概率是 $p_\pm$、导数 $\pm b/2$，故信息为 $b^2/(1-r^2)$。由 $L$ 的谱投影确定的测量能同时利用两部分；若 $a$ 或 $b$ 为零，相应的单一轴测量本身就已最优。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 由第二章 $X_{ij}=\ell(p_i,p_j)B^\circ_{ij}$。将它代入式（14.1）得到
$$
\mathcal I_\rho(X)=\sum_{ij}\frac{\ell(p_i,p_j)^2}{(p_i+p_j)/2}|B^\circ_{ij}|^2,
\qquad
D^2F[B,B]=\sum_{ij}\ell(p_i,p_j)|B^\circ_{ij}|^2.
$$
后一式的正系数在 $p_i\ne p_j$ 时严格大于前一式的对应系数；在 $p_i=p_j$ 时完全相同。因此恰在 $B$ 不连接不同本征值空间，即 $[B,\rho]=0$ 时相等。只连接同一重复本征值空间的非对角元不造成差距，因为“非对角”依赖所选基，交换性才是不依赖基的条件。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 记 $s_z=\dot p_z/p_z$，则 $\sum_zp_zs_z=0$，$\sum_zp_zs_z^2=\mathcal I$。局部无偏要求 $\sum_zp_zt_z=0$ 和 $\sum_z p_z s_z t_z=1$。加权 Cauchy–Schwarz 的等号在所有正概率结果上都要求 $t_z=c s_z$，由后一条件得 $c=1/\mathcal I$。反过来这样选择，则两条无偏条件成立且方差为 $1/\mathcal I$。若测 $L$，其谱值 $\lambda_z$ 满足 $\dot p_z/p_z=\lambda_z$，故直接报告 $\lambda_z/\mathcal I$ 就是所求形式。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 记 $L^{(j)}$ 为在第 $j$ 个张量因子作用为 $L$、其余为单位的算子。由乘积法则和 $\mathcal S_\rho(L)=X$，
$$
\mathcal S_{\rho^{\otimes n}}\left(\sum_{j=1}^n L^{(j)}\right)
=\sum_{j=1}^n \rho^{\otimes(j-1)}\otimes X\otimes\rho^{\otimes(n-j)},
$$
即所需切向量，所以 SLD 是左式括号内的和。平方取态迹时，每个平方项给 $\mathcal I_\rho(X)$，每个跨份项给 $(\operatorname{Tr}\rho L)^2=0$，故总信息为 $n\mathcal I_\rho(X)$。对各份独立测 $L$ 的谱，组合测量的分数等于各独立分数的和。其方差同样由交叉项零而等于 $n\mathcal I_\rho(X)$，所以无须联合的纠缠测量也可取等。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** $\operatorname{artanh} r=r+r^3/3+O(r^5)$，故 $1-r/\operatorname{artanh}r=r^2/3+O(r^4)$。由平方根展开，$1-\sqrt{1-r^2}=r^2/2+O(r^4)$，而旋转信息除以四精确为 $r^2$。当 $r\uparrow1$，$\operatorname{artanh}r$ 趋于无穷，$\sqrt{1-r^2}\to0$，$r^2\to1$，三者都趋向一。与均匀态相近时，两特征值彼此接近，算术、几何、对数平均的微小差别决定二阶系数；接近纯态时，小特征值趋零，对数平均与几何平均都趋零，而算术平均趋向 $1/2$，这些非交换读数便趋向同一极限。这里的极限从正定态内部取，不需要在降秩点定义 SLD。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** $A^\circ=A$，且 $A^2=\operatorname{diag}(0,1,1)$，故方差为 $1/2$。由于 $p_2=p_3$，$[A,\rho]=0$，所以 $Q_{\rm KM},I_{\rm WY},\mathcal F_\rho(A)$ 都是零。现在取 $B_{12}=B_{21}=\sqrt{2/3}$，其余为零。它的方差为 $(p_1+p_2)(2/3)=1/2$，与 $A$ 相同，但式（15.1）给
$$
\frac{\mathcal F_\rho(B)}4
=\frac{(p_1-p_2)^2}{p_1+p_2}\frac23=\frac1{18}.
$$
故 $\mathcal F_\rho(B)=2/9$。方差相同并不能说明旋转可辨性相同：此处变化来自 $B$ 连接了两个不等的特征值。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 将 $A,B$ 分别中心化，则总生成元的中心化为 $A^\circ\otimes I+I\otimes B^\circ$。在方差平方的交叉项中，两者各自的态迹都是零，故方差可加。对 Kubo–Mori 配对，在每个积分参数处，
$$
(\rho\otimes\sigma)^t(A^\circ\otimes I)(\rho\otimes\sigma)^{1-t}
=(\rho^t A^\circ\rho^{1-t})\otimes\sigma.
$$
与另一因子的中心化项取迹，因 $\operatorname{Tr}(\sigma B^\circ)=0$ 而消失；平方项各自退回本因子的配对，因为另一态迹为一。故配对可加，方差减它的 $Q_{\rm KM}$ 也可加。

偏信息可写为方差减去 $\operatorname{Tr}(\sqrt\rho A^\circ\sqrt\rho A^\circ)$，这由交换子平方展开和迹循环得到。后一个读数正是上述乘积论证在 $t=1/2$ 的固定配对，故偏信息同样可加。最后两项生成元交换，总酉轨道恰为两酉轨道的张量积。它的一阶切向量是两因子切向量在相应位置的加和，SLD 则为 $L_\rho\otimes I+I\otimes L_\sigma$；各 SLD 的基点均值为零，所以平方取迹中的交叉项消失，得到 Fisher 信息可加。除以四不改变加性。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 此处 $A^\circ=A$，$A^2=I$，方差为一。两个非对角元均为一，对数平均为 $(2/3-1/3)/(\ln(2/3)-\ln(1/3))=1/(3\ln2)$，故 Hessian 为 $2/(3\ln2)$，$Q_{\rm KM}=1-2/(3\ln2)$。平方根配对的两个系数之和为 $2\sqrt2/3$，故 $I_{\rm WY}=1-2\sqrt2/3$。由式（15.1），$\mathcal F/4=(1/3)^2=1/9$，即 $\mathcal F=4/9$。相应量约为 $Q_{\rm KM}=0.0382$、$I_{\rm WY}=0.0572$、$\mathcal F/4=0.1111$，而平方根信息的两倍约为 $0.1144$。精确的严格次序也直接由定理 15.2 和不交换性保证，不依赖这些近似数。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 用例 15.3，任意 $0<r<1$ 时态正定且与 $\sigma_x$ 不交换。两种信息均正，且
$$
\frac{\mathcal F_\rho(A)/4}{I_{\rm WY}(\rho,A)}
=\frac{r^2}{1-\sqrt{1-r^2}}=1+\sqrt{1-r^2}.
$$
$r\downarrow0$ 时比值趋向二，所以任何统一小于二的上界均会被充分小的正 $r$ 违反，即使 $r=0$ 本身因两信息同时为零而不能取比。$r\uparrow1$ 时比值趋向一，故任何统一的下界系数大于一也会被足够接近一但仍严格小于一的 $r$ 违反。两个极端均由正定、非交换的例子逼近。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

两结果的概率为 $(1\pm(\theta_1\cos\alpha+\theta_2\sin\alpha))/2$，因此在基点概率两者都是 $1/2$，梯度分别为 $\pm(\cos\alpha,\sin\alpha)^{\mathsf T}/2$。求和得到
$$
 I=\begin{pmatrix}
 \cos^2\alpha&\cos\alpha\sin\alpha\\
 \cos\alpha\sin\alpha&\sin^2\alpha
 \end{pmatrix}.
$$
这是向量 $(\cos\alpha,\sin\alpha)$ 的一维正交投影，所以沿该向量及其倍数达到对应的 SLD 方向上界；垂直方向的概率梯度投影完全为零，局部不能辨认。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

完整测量的三个结果概率均为 $1/3$，得分是 $(1,1),(-1,1),(0,-2)$。取三份等权的外积相加得 $I=J=\operatorname{diag}(2/3,2)$。前两个结果并为一项时，概率为 $2/3$ 且得分为两份的条件平均 $(0,1)$，剩下一项的得分仍为 $(0,-2)$。于是新信息为 $\operatorname{diag}(0,2)$。第二参数在两个被合并结果上的得分相同，所以它未受损；第一参数的相反得分在合并后恰好抵消。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

对某个方向取等时，该测量中每个效应的值域都必须落在 $L_u$ 的单个特征子空间内。若存在严格正定的效应，它的值域就是全空间，故 $L_u=\lambda I$。然而 SLD 满足 $\operatorname{Tr}(\rho L_u)=\operatorname{Tr}X_u=0$，所以 $\lambda=0$，推出 $X_u=0$，与假设矛盾。满秩效应正是在「单个特征子空间必须是整个空间」这一步起作用；某些非满秩效应则可以只读取一个真子空间。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

直接相乘得 $\sigma_x\sigma_z=-\mathrm i\sigma_y$、$\sigma_z\sigma_x=\mathrm i\sigma_y$，所以 $[L_1,L_2]=-2\mathrm i\sigma_y\ne0$。在 $\rho=I/2$ 时其相对于 $\rho$ 的迹为 $-\mathrm i\operatorname{Tr}\sigma_y=0$。根据定理 16.1，若能共同取等，所有效应的值域必须张成全空间且各自位于共同特征子空间；这会迫使交换子为零。因此这个零迹不允许共同谱测量。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

独立复制的联合概率是各项概率之积，故联合得分为 $\sum_{b=1}^N\ell_{a_b}$。在基点每项得分均值为零且独立，故交叉外积期望为零，总信息是 $NJ$。可以报告
$$
 T=(NJ)^{-1}\sum_{b=1}^N\ell_{a_b}.
$$
该报告基点均值为零，与联合得分的配对为单位矩阵，故局部无偏；协方差为 $(NJ)^{-1}$。任意联合广义测量的结果概率不能假定分解为单份概率乘积，因而联合得分不一定是这一串独立得分之和；这里没有给任意联合测量的可达界。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

切向 $u=e_x$ 与 $r$ 垂直，式 (17.1) 前的解给 $a=0,b=e_x$，所以 $L_x=\sigma_x$，$J(e_x,e_x)=1$。径向 $u=e_z$ 时 $a=-s/(1-s^2)$、$b=e_z/(1-s^2)$，所以
$$
 L_z=\frac{\sigma_z-sI}{1-s^2},\qquad J(e_z,e_z)=\frac1{1-s^2}.
$$
径向变化影响基点的本征值，临近球边时较小本征概率会对 Fisher 权重 $1/p_a$ 更敏感；切向的单位 Bloch 坐标导数没有这种径向加权。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

基点有 $J=I_3$。测 $\sigma_x$ 的信息是 $e_xe_x^{\mathsf T}$，测 $\sigma_y$ 的信息是 $e_ye_y^{\mathsf T}$。由于设定以已知概率被独立选取并可以记录，二者信息等权相加，得 $I_{\mathrm{cl}}=\operatorname{diag}(1/2,1/2,0)$。它的迹为一，所以已用尽迹预算；但是沿 $z$ 没有信息。迹饱和只说使用了全部预算，并不保证三个方向都灵敏。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

三轴的投影测量各只读自己的方向，对 $x,y$ 的单方向信息为一，对 $z$ 为 $(1-s^2)^{-1}$。乘设定概率后
$$
 I_{\mathrm{cl}}=\operatorname{diag}\left(\tfrac15,\tfrac3{10},\tfrac1{2(1-s^2)}\right),\qquad
 F=\operatorname{diag}\left(\tfrac15,\tfrac3{10},\tfrac12\right).
$$
因为 $J=\operatorname{diag}(1,1,(1-s^2)^{-1})$，径向较大的最佳单方向灵敏度被 $J^{-1/2}$ 的两次乘法约掉。$F$ 读到的是各方向获得自己最优信息的比例，不是同一 Bloch 坐标长度下的原始数值。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

在 $r=0$，两结果概率都是 $1/2$，关于坐标的梯度分别为 $\pm\lambda e_z/2$，故
$$
 I_{\mathrm{cl}}=\lambda^2e_ze_z^{\mathsf T},\qquad
 \operatorname{tr}(J^{-1}I_{\mathrm{cl}})=\lambda^2<1.
$$
两个效应有特征值 $(1+\lambda)/2,(1-\lambda)/2$，在 $\lambda<1$ 时都严格正定，不是秩一效应；对应的 $|n_a|=\lambda$ 小于一。这就是定理 17.1 的迹估计中出现严格不等的步骤。若取 $\lambda=1$ 才成为正交投影，迹为一。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

$\det(I_{\mathrm{cl}})/\det J=\det F$。设 $F$ 的特征值为 $q_1,q_2,q_3\ge0$，且和至多为一。由算术—几何平均，
$$
 \det F=q_1q_2q_3\le\left(\frac{q_1+q_2+q_3}{3}\right)^3\le\frac1{27}.
$$
两处同时取等要求三个特征值均为 $1/3$，于是唯一归一化信息矩阵为 $F=I_3/3$。按定理 17.1，独立等概率选择三个实现正交归一化方向的投影测量（并保留其设定）实现它。

</div>

## 第十八章　Bures 距离与密度矩阵的幅度对齐

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

共同的对角基中，两边开方后逐项相乘，迹是 $2\sqrt{(3/4)(1/4)}=\sqrt3/2$。故 $f=\sqrt3/2$、$d_{\rm B}^2=2-\sqrt3$。因为 $C=\sqrt\rho\sqrt\omega$ 已是正半定对角矩阵，取 $U=I$ 的实迹已等于它的迹范数。因此正平方根本身就是一组最优对齐，不需额外旋转辅助空间。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

两态都是投影，保真度根为 $|\langle0,+\rangle|=1/\sqrt2$，故 $d_{\rm B}^2=2-\sqrt2$。它们的正平方根就是自身，若不对齐，得到
$$
\|\rho-\omega\|_{\rm HS}^2=\operatorname{Tr}\rho^2+\operatorname{Tr}\omega^2-2\operatorname{Tr}(\rho\omega)=2-2\cdot\tfrac12=1.
$$
因为 $2-\sqrt2<1$，这个例子中只比较正平方根并非最优。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

$d_{\rm B}^2=2$ 等价于 $f=0$，而 $f$ 是 $\sqrt\rho\sqrt\omega$ 的非负奇异值之和。这只有在乘积矩阵为零时出现。乘积为零等价于 $\operatorname{ran}\sqrt\omega\subseteq\ker\sqrt\rho$。正半定矩阵与它的正平方根有相同的像和核，且核是像的正交补，所以这正是两态支撑子空间正交。反向从正交支撑同样推出乘积为零。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

令 $\omega$ 的特征值为 $q_i$。在其特征基中，单位向量 $v$ 给 $\langle v,\omega v\rangle=\sum_i q_i|v_i|^2$，是特征值的凸组合，故上下界是 $q_{\max},q_{\min}$。它们分别由对应特征子空间中的单位向量取得。纯态公式给最大根保真度 $\sqrt{q_{\max}}$、最小根保真度 $\sqrt{q_{\min}}$，相应距离由（18.1）分别是最小值 $\sqrt{2-2\sqrt{q_{\max}}}$ 和最大值 $\sqrt{2-2\sqrt{q_{\min}}}$。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

因 $r\cdot s=0$，$\operatorname{Tr}(\rho\omega)=1/2$。两态的本征值分别为 $(4/5,1/5)$ 和 $(9/10,1/10)$，故行列式为 $4/25$ 与 $9/100$。从二阶平方根公式，
$$
f^2=\frac12+2\sqrt{\frac4{25}\frac9{100}}
=\frac12+\frac6{25}=\frac{37}{50},\qquad
d_{\rm B}^2=2-2\sqrt{\frac{37}{50}}.
$$
第一项只由 Bloch 向量的内积给出；第二项含两个向量长度造成的正定程度。

</div>

## 第十九章　Bures 的局部度量与单量子位半球

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

取同时对角的路径 $\rho_t=\rho+tX$，其概率为 $p_i+t x_i$，对够小的 $|t|$ 均为正。以 $\sqrt{p_i+t x_i}=\sqrt{p_i}+t x_i/(2\sqrt{p_i})+o(t)$ 代入交换态距离式，
$$
d_{\rm B}^2=t^2\sum_i\frac{x_i^2}{4p_i}+o(t^2).
$$
故 $g_{\rm B,\rho}(X,X)=\sum_i x_i^2/(4p_i)$。SLD 的对角元 $L_{ii}=x_i/p_i$，其信息 $\sum_i p_i L_{ii}^2=\sum_i x_i^2/p_i$，确为局部 Bures 平方系数的四倍。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

由指数乘积求导，$X=-\mathrm i[H,\rho]$。直接算得
$$
X=\begin{pmatrix}0&\mathrm i/4\\-\mathrm i/4&0\end{pmatrix}.
$$
两个对角元都为零，故只记录这个基下占据数在一阶会读不到变化。但非对角两项各有模平方 $1/16$，分母 $p_1+p_2=1$，于是（19.3）给 $g_{\rm B,\rho}(X,X)=1/16$。这里 $\rho_t$ 的本征值也不变，改变的是相对于固定基的特征方向。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

横向取 $\delta r=e_1$，则 $|dr|^2=1$、$r\cdot dr=0$，得平方长度 $1/4$。径向取 $\delta r=e_3$，式（19.5）给
$$
\frac14\left(1+\frac{r_0^2}{1-r_0^2}\right)=\frac{1}{4(1-r_0^2)}.
$$
当 $r_0$ 接近零时，两方向接近同一长度尺度；当 $r_0\uparrow1$，横向仍固定为 $1/4$，径向的平方系数发散。这是径向坐标关于半球高度变化越来越陡造成的，不意味着到边界的有限距离无穷大。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

两个半球向量是 $(1,0,0,0)$ 和 $(4/5,0,0,3/5)$，夹角 $\Theta=\arccos(4/5)$，所以所求最短路径长是 $\Theta/2$。有限距离则为
$$
2\sin(\Theta/4)=\sqrt{2-\frac{6}{\sqrt{10}}}.
$$
两者不同，因为 $\Theta>0$ 时 $\sin(\Theta/4)<\Theta/4$。球面短弧可按 $q(u)=(\cos(u\Theta),0,0,\sin(u\Theta))$ 参数化，$0\le u\le1$；投回 Bloch 坐标后就是沿第三轴从零到 $3/5$ 的径向线段，按 $r_3(u)=\sin(u\Theta)$ 的参数前进。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

初态纯，$|r_0|=1$，所以（18.2）中两个平方根的乘积消失，而 $r_0\cdot r_t=1-t$。于是 $f^2=1-t/2$，从而
$$
d_{\rm B}(r_0,r_t)^2=2-2\sqrt{1-t/2}
=\tfrac12t+O(t^2).
$$
所以 $d_{\rm B}(r_0,r_t)/t\sim1/\sqrt{2t}$，从右侧趋于无穷，没有有限的线性速度极限。这正是满秩处二次极限不能直接延到纯态边界的例子。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1 解。** 取 $W_0=\operatorname{diag}(1,0,0)$、$W_1=\operatorname{diag}(0,1/\sqrt2,1/\sqrt2)$。其交叉乘积为零，所以最优重叠为零，角距离 $\theta=\pi/2$。代入 (20.2)，
$$
 W_t=\cos(\pi t/2)W_0+\sin(\pi t/2)W_1,
 \qquad
 \rho_t=\operatorname{diag}\left(\cos^2\frac{\pi t}2,\,
                \frac12\sin^2\frac{\pi t}2,\,
                \frac12\sin^2\frac{\pi t}2\right).
$$
三项均非负且和为一。这条路径有精确的角距离 $\vartheta(\rho_s,\rho_t)=|s-t|\pi/2$；对 $0<t<1$，三个对角项都严格正，即途中的状态反而满秩。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2 解。** 取端点为 $|0\rangle\langle0|$ 和 $|1\rangle\langle1|$，角距离 $\pi/2$。第一种对齐选择 $W_0=|0\rangle\langle0|$、$W_1=|1\rangle\langle0|$，交叉乘积为零，(20.2) 产生幅度 $W_t=|v_t\rangle\langle0|$，其中
$$
 |v_t\rangle=\cos(\pi t/2)|0\rangle+\sin(\pi t/2)|1\rangle.
$$
故沿途是纯态 $|v_t\rangle\langle v_t|$。第二种选择为 $W'_0=|0\rangle\langle0|$、$W'_1=|1\rangle\langle1|$，两者交叉乘积亦为零。得到
$$
 \rho'_t=\operatorname{diag}(\cos^2(\pi t/2),\sin^2(\pi t/2)).
$$
对于 $0<t<1$，该状态秩为二而第一条路径的状态秩为一，二者不同。定理 20.2 对两个对齐均适用，故皆有总路径长度 $\pi/2$，证明最短路径并非总唯一。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3 解。** 两态交换，正平方根已经最优对齐。根保真度为 $2\sqrt{(3/4)(1/4)}=\sqrt3/2$，故
$$
 \theta=\arccos(\sqrt3/2)=\pi/6,\qquad
 d_{\rm B}=\sqrt{2-\sqrt3}=2\sin(\pi/12).
$$
中点幅度是两正平方根的相同正系数线性组合，因此两个对角元相等；每个幅度范数为一，故中点幅度为 $I_2/\sqrt2$，中点状态为 $I_2/2$。角距离从任一端点到中点为 $\pi/12$。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4 解。** 写 $W_t=aW_0+bW_1$，其中 $a,b\ge0$ 为 (20.2) 的系数。因两个端点密度矩阵均至少为 $mI$，方阵幅度的最小奇异值均至少为 $\sqrt m$，故 $W_i^*W_i\ge mI$。又 $W_0^*W_1$ 正半定，且其最小奇异值至少为 $\sigma_{\min}(W_0)\sigma_{\min}(W_1)\ge m$（逐次使用 $\|Av\|\ge\sigma_{\min}(A)\|v\|$）。故
$$
 W_t^*W_t=a^2W_0^*W_0+b^2W_1^*W_1+2abW_0^*W_1
           \ge m(a+b)^2I .
$$
而 $\|W_t\|_{\rm HS}=1\le a\|W_0\|_{\rm HS}+b\|W_1\|_{\rm HS}=a+b$，所以 $W_t^*W_t\ge mI$。$W_tW_t^*$ 与 $W_t^*W_t$ 有相同的特征值（它们均为奇异值平方），故中间状态亦满足下界。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5 解。** 相邻分割点角距离为 $\theta/N$，所以弦长之和为
$$
 N\cdot2\sin(\theta/(2N)).
$$
因为 $\theta/(2N)>0$ 且不超过 $\pi/4$，有严格不等式 $\sin x<x$，故弦长和小于 $\theta$。当 $N\to\infty$ 时，$\sin(\theta/(2N))/(\theta/(2N))\to1$，弦长和趋于 $\theta$。所以有限弦距离和连续路径长度虽不同，却在细分极限中连接起来。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1 解。** 两个输入密度矩阵为
$$
 \rho=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix},\quad
 \omega=\frac12\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
$$
两纯态向量正交，所以输入根保真度为零、角距离为 $\pi/2$、Bures 弦长为 $\sqrt2$。去相干映射删去非对角元后，两个输出均为 $\operatorname{diag}(1/2,1/2)$，完全相同，故输出根保真度为一，角距离和弦长均为零。距离严格缩小，符合 (21.3)。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2 解。** 两 Kraus 矩阵分别满足 $K_0^*K_0=\operatorname{diag}(1,1-\gamma)$ 与 $K_1^*K_1=\operatorname{diag}(0,\gamma)$，求和为单位阵。对两个基纯态，
$$
 \Phi(|0\rangle\langle0|)=\operatorname{diag}(1,0),\qquad
 \Phi(|1\rangle\langle1|)=\operatorname{diag}(\gamma,1-\gamma).
$$
输出两态交换，根保真度为 $\sqrt\gamma$，角距离为 $\arccos\sqrt\gamma$，弦长平方为 $2-2\sqrt\gamma$。$\gamma=0$ 时输入的两种距离完全保持；$\gamma>0$ 时均严格减少，且 $\gamma=1$ 时两个输出完全相同。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3 解。** 幺正映射只有一个 Kraus 矩阵 $U$，满足 $U^*U=I$，逆映射 $Y\mapsto U^*YU$ 也是保迹 Kraus 映射，在所有态上恢复原输入。由推论 21.3，距离保持。若固定辅助态的谱分解为 $\tau=\sum_j\lambda_j |e_j\rangle\langle e_j|$，取
$$
 K_jv=\sqrt{\lambda_j}\,v\otimes e_j .
$$
由 $\sum_j\lambda_j=1$ 知 $\sum_jK_j^*K_j=I$，且 $\sum_jK_j\rho K_j^*=\rho\otimes\tau$。恢复映射用对辅助空间的部分迹，其 Kraus 分块可取 $J_j=I\otimes\langle e_j|$，满足 $\sum_jJ_j^*J_j=I$，并将 $\rho\otimes\tau$ 恢复为 $\rho\operatorname{Tr}\tau=\rho$。所以添加固定辅助态也完全保持根保真度、角距离及 Bures 弦长。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4 解。** 合并前根保真度为
$$
 \sqrt{(1/2)\cdot0}+\sqrt{(1/2)(1/2)}+\sqrt{0\cdot(1/2)}=1/2.
$$
第一、第三分量组成的组在两概率向量下总质量均为 $1/2$；第二个分量也均为 $1/2$。所以合并后的两向量相同，根保真度为一。第一组的两个平方根向量分别为 $(1/\sqrt2,0)$ 与 $(0,1/\sqrt2)$，它们内积为零，而两长度的乘积为 $1/2$，所以该组的 Cauchy–Schwarz 严格。第二组取等，总体根保真度增加量正好为 $1/2$。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5 解。** 固定一组 $A$，令 $a=(\sqrt{p_i})_{i\in A}$、$b=(\sqrt{q_i})_{i\in A}$，它们的坐标均非负。合并前该组贡献为 $a\cdot b$，合并后为 $\|a\|\|b\|$。若二者非零，Cauchy–Schwarz 等号当且仅当它们线性相关；由于非负且均非零，恰当且仅当存在正比例系数 $\lambda$ 使 $a=\lambda b$，等价于该组两个概率向量成固定比例。若某一方的总质量为零，整个平方根向量为零，合并前后的贡献都为零，自动取等。每组差值均非负，因此整体取等恰要求每一组要么自动为零，要么两个非零平方根向量成正比例。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** $M=\operatorname{diag}(3/2,\sqrt{7/12})$，由 $MPM=Q$ 可验证最优性。$Z=\sqrt P\sqrt Q=\operatorname{diag}(3/8,\sqrt{21}/8)$，因为分块矩阵是 $\binom{\sqrt P}{\sqrt Q}(\sqrt P\ \sqrt Q)$ 所得的 Gram 矩阵，故可行。其目标迹 $(3+\sqrt{21})/8$。另一方面 $\operatorname{Tr}(PM)$ 等于相同量，$\operatorname{Tr}(QM^{-1})=\operatorname{Tr}(PM)$，所以上下界证书完全相等。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** $M$ 的特征值为三和一，严格正定。计算 $Q=\begin{pmatrix}9&6\\6&6\end{pmatrix}$，亦正定且恰满足 $MPM=Q$。将等式左右乘 $\sqrt P$，得 $(\sqrt P M\sqrt P)^2=\sqrt P Q\sqrt P$，左边底矩阵正定，故正平方根唯一性给 $M$ 正是 (22.4)，从而唯一最优。$f(P,Q)=\operatorname{Tr}(PM)=6$。用 $X=I$ 的上界为 $(3+15)/2=9$，比正确值大三，与非最优矩阵的误差证书一致。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 正交投影乘积为零，根保真度为零。取 $X_\epsilon=\operatorname{diag}(\epsilon,1/\epsilon)$，两项 $\operatorname{Tr}(PX_\epsilon),\operatorname{Tr}(QX_\epsilon^{-1})$ 都为 $\epsilon$，上界趋零。但任一正定 $X$ 的相关两个对角期望都严格正，故不能达到零。分块取 $Z=0$ 即可行且目标为零，由变分上界极限知它达到最佳。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 两组最佳分块分别以 $Z_1,Z_2$ 为非对角块，两个半正定块矩阵的凸组合依旧半正定。对应混合矩阵的可行 $Z=\lambda Z_1+(1-\lambda)Z_2$ 的目标值为 $\lambda f(P_1,Q_1)+(1-\lambda)f(P_2,Q_2)$，而混合根保真度作为最大值不小于它。取两对相反正交纯投影、$\lambda=1/2$ 时，两对原值为零，混合矩阵双方为 $I/2$，值为一，因此严格。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** $\mathcal U_I=(\operatorname{Tr}\rho+\operatorname{Tr}\omega)/2=1$，故 $f\le1$。若两者正定且 $f=1$，则 $I$ 达到变分最小值；唯一性迫使 $M=I$，故 $\omega=M\rho M=\rho$。反过来若 $\rho=\omega$，$\sqrt\rho\sqrt\rho=\rho$ 有迹范数一，故取等。这里等号证明特意按题意使用正定唯一性；奇异两态的取等也可由幅度最佳重叠的 Cauchy–Schwarz 等号条件证明。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 未归一化时 $M_0\,\operatorname{diag}(2,1)\,M_0=\begin{pmatrix}9&6\\6&6\end{pmatrix}$。归一化后需 $M=M_0/\sqrt5$，确有 $M\rho M=\omega$。其特征向量 $e_\pm=(1,\pm1)^\mathsf T/\sqrt2$，特征值分别 $3/\sqrt5,1/\sqrt5$。$\rho$ 在这两个基的读数为 $(1/2,1/2)$，另一态的读数由 $q_i=\mu_i^2p_i$ 得 $(9/10,1/10)$。平方根重叠为 $3/\sqrt{20}+1/\sqrt{20}=2/\sqrt5$，恰等于 $\operatorname{Tr}(M\rho)$，即根保真度。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 两态为
$$
 \rho=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
 \omega=\begin{pmatrix}9/25&12/25\\12/25&16/25\end{pmatrix}.
$$
差矩阵为 $\frac1{25}\begin{pmatrix}16&-12\\-12&-16\end{pmatrix}$，平方为 $\frac{16}{25}I$，迹为零，特征值 $\pm4/5$。故 $D=4/5$，纯态根保真度为 $|\psi^*\varphi|=3/5$，因此 $\sqrt{1-f^2}=4/5=D$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 迹距离为 $(0+3/4+3/4)/2=3/4$，平方根重叠仅第一位置贡献 $1/4$，所以 $f=1/4$。左界 $1-f=3/4$ 恰取等，右界 $\sqrt{1-1/16}=\sqrt{15}/4$ 严格大于 $3/4$。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 两 Bloch 向量等长 $1/2$，相差的长度为 $1/\sqrt2$，故 $D=1/(2\sqrt2)$。公式 (23.5) 给 $f^2=(1+0+3/4)/2=7/8$，故 $\sqrt{1-f^2}=1/(2\sqrt2)$。矩阵为 $\rho=I/2+\sigma_1/4$、$\omega=I/2+\sigma_2/4$，交换子 $[\rho,\omega]=[\sigma_1,\sigma_2]/16=i\sigma_3/8\ne0$。因此不交换的混合态也能够达到右界。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 两态差的特征值为 $\pm1/2$，所以 $D=1/2$。根保真度 $f=1/\sqrt2$。代入得 $1-f^2-D^2=1-1/2-1/4=1/4$，与第三式给的 $\tfrac14(1-0)^2$ 一致。两 Bloch 向量长度为零与一，故右界等号条件不满足，事实上 $D=1/2<1/\sqrt2$。

</div>

## 第二十四章

[回到本章习题](24_sld_channel_information_loss_and_equality.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 由 SLD 方程，$L=a\sigma_x+b(\sigma_z-rI)/(1-r^2)$。去相干后 $\rho$ 不变而切向量只剩 $b\sigma_z/2$，故 $B=b(\sigma_z-rI)/(1-r^2)$，且 $A=B$、$D=0$。第一笔损失为 $\operatorname{Tr}[\rho(a\sigma_x)^2]=a^2$，只在 $a=0$ 时无损。平行分量给出的信息 $b^2/(1-r^2)$ 不受影响。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 乘积态的切向量是 $\dot\alpha\otimes\beta+\alpha\otimes\dot\beta$，逐项代入 SLD 方程给 $L=L_\alpha\otimes I+I\otimes L_\beta$。输出为 $\alpha,\dot\alpha$，故其 SLD 的折回为 $L_\alpha\otimes I$，且保留平方。于是剩下的损失为
$$
 \operatorname{Tr}[(\alpha\otimes\beta)(I\otimes L_\beta)^2]
 =\operatorname{Tr}(\beta L_\beta^2).
$$
乘积迹因子 $\operatorname{Tr}\alpha=1$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 输入 $L=\sigma_x$。输出 $\sigma=(I+\gamma\sigma_z)/2$、$Y=\sqrt{1-\gamma}\,\sigma_x/2$，所以 $B=\sqrt{1-\gamma}\,\sigma_x$。由两个 Kraus 矩阵相乘，$\Phi^*(\sigma_x)=\sqrt{1-\gamma}\,\sigma_x$，故 $A=(1-\gamma)\sigma_x$。保单位元给 $\Phi^*(B^2)=(1-\gamma)I$，而 $A^2=(1-\gamma)^2 I$。因此两笔损失依次为 $\gamma^2$、$\gamma(1-\gamma)$，总计 $\gamma$；输入和输出信息分别确为一与 $1-\gamma$。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 写三处信息为 $I_0,I_1,I_2$。总损失 $I_0-I_2=(I_0-I_1)+(I_1-I_2)$；由 (24.2)，括号中的两项各自非负，不能在求和时相互抵消。总损失为零恰好等价于每一步都无损，也等价于在每一步用各自的 SLD 和等距扩张满足定理的等号条件。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 在零点，$\dot\alpha_0=a\sigma_z/2$ 而 $\dot\beta_0=0$，故丢去第二因子损失零，保留的信息为 $a^2>0$。然而 $\alpha_0=\alpha_\pi=I/2$，$\beta_0=I/2$ 而 $\beta_\pi=(I+2b\sigma_z)/2$，两个输入不同却给同一输出。因此没有一个固定恢复规则能在整族的所有参数处还原输入；基点的无损没有包含这个全局性质。

</div>

## 第二十五章

[回到本章习题](25_flagged_state_mixtures_and_sld_variance_loss.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** 每支的两个概率为 $(1\pm\theta)/2,(1\mp\theta)/2$，导数依次为 $\pm 1/2,\mp1/2$。信息都是
$$
 \frac14\left(\frac{2}{1+\theta}+\frac{2}{1-\theta}\right)
 =\frac1{1-\theta^2}.
$$
混合态恒定，故 $L=0$。固定权重又使 $M_\pm=L_\pm$，代入 (25.2) 得两份信息的平均，仍为 $1/(1-\theta^2)$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 在零点，$p_\pm=1/2$ 且 $\dot p_\pm=\pm1$，内部 SLD 为零，故标签信息是四。混合态为 $(I+2a\theta\sigma_z)/2$，在零点 SLD 为 $2a\sigma_z$，信息是 $4a^2$。因此损失为 $4(1-a^2)>0$；这也可由两支的 $M_\pm=\pm2I$ 直接代入 (25.2) 核对。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** 每支都由 $\alpha_\theta$ 的 SLD 给 $L_j=L_\alpha\otimes I$；具体 $\beta_j$ 不影响这个表达式，因为 $\dot\rho_j=\dot\alpha\otimes\beta_j$。混合后为 $\alpha_\theta\otimes\sum_j p_j\beta_j$，第二因子仍不随参数变化，且 SLD 仍是 $L_\alpha\otimes I$。因此每一个 $M_j-L$ 都为零。这里并不要求各 $\beta_j$ 同时对角化。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 设 $w_{ij}=p_j q_{i|j}$、$u_i=\sum_jw_{ij}$，均为正。对定角基，$M_{j,ii}=\dot w_{ij}/w_{ij}$。无标签分数为
$$
 \frac{\dot u_i}{u_i}
 =\sum_j \frac{w_{ij}}{u_i}\frac{\dot w_{ij}}{w_{ij}}.
$$
这是条件在 $i$ 上的平均，$w_{ij}/u_i$ 正是给定 $i$ 的标签分布。无损要求在每个固定 $i$ 上，所有正概率标签 $j$ 给出同一个联合分数；换言之，联合分数已经只依赖留下来的读数 $i$。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 令 $q_b=\sum_{j\in G_b}p_j$、$\bar\rho_b=q_b^{-1}\sum_{j\in G_b}p_j\rho_j$，新标签态为 $\bigoplus_b q_b\bar\rho_b$。若 $\bar L_b$ 是 $\bar\rho_b,\dot{\bar\rho}_b$ 的 SLD，新 SLD 的第 $b$ 块是 $\bar M_b=\bar L_b+(\dot q_b/q_b)I$。对每个旧标签 $j$ 取一个 Kraus 矩阵 $|b(j)\rangle\langle j|\otimes I$，它把组内块求和，折回新 SLD 时把对应组的 $\bar M_b$ 复制到每个旧块。其平方也按同样规则折回，故 (24.2) 的第二项为零，总损失为
$$
 \sum_b\sum_{j\in G_b}p_j\operatorname{Tr}\big[\rho_j(M_j-\bar M_b)^2\big].
$$
无损当且仅当每组内 $M_j$ 都等于 $\bar M_b$。若每组内 $M_j$ 本就一致，把组的切向量也相加即可检查这共同值满足组的 SLD 方程，因此也是充分条件。

</div>


## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

由 (26.4)，$p_1=1,p_2=0$，$L_{11}=0$，$L_{12}=2c$、$L_{21}=2\bar c$，而 $L_{22}$ 可为任意实数 $a$。故所有解为 $\begin{pmatrix}0&2c\\2\bar c&a\end{pmatrix}$。计算 $\operatorname{Tr}\rho L^2=(L^2)_{11}=4|c|^2$，和自由参数 $a$ 无关。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

$\rho(0)=\operatorname{diag}(1,0)$，右导数 $X=\operatorname{diag}(-1,1)$。核块为 $X_{22}=1$，违反 $QXQ=0$，所以有限矩阵 SLD 方程的第 $(2,2)$ 项会要求 $1=0$，无解。对 $0<t<1$ 的标准基概率 $(1-t,t)$，Fisher 信息为 $1/(1-t)+1/t=1/[t(1-t)]$，当 $t\downarrow0$ 发散。双侧状态曲线若在核方向有这样的一阶变化，负时间将违反非负性。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

取 $A=1,B=0,C=c$，(26.2) 给
$$
 \rho(t)=\frac1{1+t^2|c|^2}
       \begin{pmatrix}1&tc\\t\bar c&t^2|c|^2\end{pmatrix}.
$$
分子为向量 $(1,t\bar c)^\mathsf T$ 的外积，所以半正定、秩一，迹归一为一。分母在零点为一且导数为零，分子导数恰为原 $X$，因此确为该切向量的双侧实现。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

唯一可能非零的确定项为 $L_{13}=L_{31}=2a/(1/3)=6a$，其余有正分母的项均零，核块取零即可。故取 $L=6a(e_1e_3^*+e_3e_1^*)$。信息值为 $(1/3)(6a)^2=12a^2$，与公式中两条支撑–核交叉项的和一致。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

标准基测量的概率为 $(1,0)$、两个概率导数均为零（$X$ 的对角项零），故常规信息为零。根据习题26.1，上界为 $4|c|^2$，只在 $c=0$ 时取等。若有非零支撑旋转，需要改用适当的 SLD 谱测量才能获得这部分一阶信息。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

基点秩一，任意充分小非零 $t$ 时两个对角值严格正，秩二。然而 $X=0$ 且 $Y=0$，所以 $\mathcal C=0$，SLD 信息也零。直接由 (27.2) 得 $d_B^2=2-2\sqrt{1-t^4}=t^4+O(t^8)$。这说明二阶系数为零不表示完整的固定秩性，只表示在二阶尺度上不可见新生秩。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

两对角值和一，在 $\gamma=0$ 时恒为原状态；若 $\gamma>0$，充分小的 $|t|$ 使 $0\le\gamma t^2<1$，两值均非负。$X=0$，所以 SLD 信息为零。$Y_{QQ}=2\gamma$，而耦合项为零，故 $\mathcal C=\gamma$，(27.7) 的值为 $\gamma$。于是同一基点、同一零切向量可对应不同的二阶 Bures 长度系数。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

取标准基。$\rho_{22}(t)=(1-\gamma t^2)\sin^2t+\gamma t^2\cos^2t=(1+\gamma)t^2+O(t^4)$，而非对角项为 $(1-2\gamma t^2)\sin t\cos t=t+O(t^3)$。故 $X=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，$Y_{QQ}=2(1+\gamma)$，SLD 信息为四。核块的耦合减项为一，所以 $\operatorname{Tr}\mathcal C=(1+\gamma)-1=\gamma$，Bures 系数 $1+\gamma$。另一方面基点纯态给 $F_{\rm root}=\sqrt{\rho_{11}(t)}=\sqrt{1-(1+\gamma)t^2+O(t^4)}$，于是 $d_B^2=(1+\gamma)t^2+O(t^4)$，一致。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

基点概率为 $(1,0)$，一阶概率导数都零，常规 Fisher 信息为零。当 $0<|t|<1/\sqrt\gamma$，概率导数分别为 $-2\gamma t,2\gamma t$，所以 Fisher 信息
$$
 \frac{4\gamma^2t^2}{1-\gamma t^2}+
          \frac{4\gamma^2t^2}{\gamma t^2}
     =\frac{4\gamma}{1-\gamma t^2}\ \longrightarrow4\gamma .
$$
此极限的四分之一等于习题27.2的局部 Bures 系数 $\gamma$。这条关系在本例直接成立，不意味着所有秩变化曲线的任意测量 Fisher 极限都等于四倍 Bures 系数。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

习题26.3的核对角块为 $t^2|c|^2/(1+t^2|c|^2)=t^2|c|^2+O(t^4)$，故 $Y_{QQ}/2=|c|^2$。同时 $A=1$、$X_{QP}=\bar c$、$X_{PQ}=c$，故耦合项也是 $|c|^2$。两者之差零。一般支撑维数时，由 (26.2) 构造的矩阵 Schur 补严格等于零；归一化乘共同正标量后仍为零。引理27.1将此恒等式的二阶项提取出来，即 $Y_{QQ}/2=X_{QP}A^{-1}X_{PQ}$。

</div>


## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

两输入同时对角化，故 $H(A,B)=\operatorname{diag}(8/5,9/5)$、$A\#B=\operatorname{diag}(2,3)$、$M(A,B)=\operatorname{diag}(5/2,5)$。逐个坐标有 $8/5<2<5/2$、$9/5<3<5$，于是这里的两差矩阵均严格正定。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

$G$ 的第一主子式为八、行列式为 $16-4=12>0$，所以 $G>0$。直接相乘
$$
 \begin{pmatrix}8&2\\2&2\end{pmatrix}
 \begin{pmatrix}1/4&0\\0&1\end{pmatrix}
 \begin{pmatrix}8&2\\2&2\end{pmatrix}
 =\begin{pmatrix}20&8\\8&5\end{pmatrix}=B.
$$
故 $G=A\#B$。$\det A=4,\det B=100-64=36$，所以 $\sqrt{\det A\det B}=12=\det G$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

因 $A=I$，条件等价于 $X^2\le B$。$X_1^2=B$，所以可行，尽管它有负特征值；$X_2^2=\operatorname{diag}(4,16)$，不满足条件。最大交叉块为 $B^{1/2}=\operatorname{diag}(2,3)$，确有 $X_1\le B^{1/2}$。一般最大元性质说 $X\le G$，不假定交叉块一定正定。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

两对的几何平均均为 $2I$，右端为 $2I$。两个混合输入均为 $(5/2)I$，左端为 $(5/2)I$，故差为 $(1/2)I>0$。说明即使两对输入都是正定且分别交换，联合凹性仍可严格。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

规格化后的两差分别是
$$
 f(C)=\tfrac12(I+C)-C^{1/2},\qquad
 g(C)=C^{1/2}-2C(I+C)^{-1}.
$$
二者标量谱函数在 $c>0$ 非负且唯一零点均为 $c=1$，故 $\ker f(C)=\ker g(C)=\ker(C-I)$。原两差是相应规格化差作合同 $A^{1/2}f(C)A^{1/2}$、$A^{1/2}g(C)A^{1/2}$。外侧乘子可逆，因而两核恰为 $A^{-1/2}\ker(C-I)$，也就是题述集合。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

$H_t=(3/8+1/32)^{-1}=32/13$。由 (29.4)，$u=(3/8)(32/13)=12/13,\ v=(1/32)(32/13)=1/13$，确实 $u+v=1$。目标值为
$$
 \frac{2(12/13)^2}{3/4}+\frac{8(1/13)^2}{1/4}
 =\frac{384+32}{169}=\frac{32}{13}.
$$
唯一性由正定二次增量或定理29.2得出。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

共同对角基中按 $a^{1-t}b^t$ 计算。$G_{1/4}(A,B)=\operatorname{diag}(81^{1/4},16^{3/4})=\operatorname{diag}(3,8)$。交换输入并取 $t'=3/4$ 后，指数仍分别落在原来的两个输入上，结果完全相同。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

$c_{1/2}=\int_0^\infty\lambda^{-1/2}(1+\lambda)^{-1}d\lambda=2\int_0^\infty(1+u^2)^{-1}du=\pi$。在矩阵 $(I,C)$ 处，$H_{\lambda/(1+\lambda)}=(1+\lambda)C(C+\lambda I)^{-1}$。约掉积分权中的 $1+\lambda$，正好得到 (28.1)：
$$
 G_{1/2}(I,C)=\pi^{-1}\int_0^\infty
       \lambda^{-1/2}C(C+\lambda I)^{-1}d\lambda=C^{1/2}.
$$

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

$L(A,B)=\operatorname{diag}(3/\log4,4)$；另外三个平均分别为 $\operatorname{diag}(8/5,4)$、$\operatorname{diag}(2,4)$、$\operatorname{diag}(5/2,4)$。第一坐标 $8/5<2<3/\log4<5/2$，第二坐标完全相同，所以每个相邻差均为秩一半正定，但不是严格正定。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

在非对角矩阵单位上，三个平均的标量分别为 $j=(3/4+1/4)/2=1/2$，$k=(1/2)/\log3$，$h=[\tfrac12(4/3+4)]^{-1}=3/8$。由于 $X$ 的两处非零条目都为一，逆配对依次是
$$
 \langle X,\mathcal J_\rho^{-1}X\rangle=4,\quad
 \langle X,\mathcal K_\rho^{-1}X\rangle=4\log3,\quad
 \langle X,\mathcal H_\rho^{-1}X\rangle=16/3.
$$
$4<4\log3<16/3$，与逆序吻合。第一条严格因两谱值不同，后一条也严格在这个方向。

</div>


## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

$V^*TV=(2+8)/2=5$，故左侧 $1/5$。而 $V^*T^{-1}V=(1/2+1/8)/2=5/16$，两侧之差为 $5/16-1/5=9/80>0$。映入的直线不在 $T$ 下不变，所以由引理30.1也能预知严格差值。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

左侧为 $-\log5$，右侧为
$$
 \frac{-\log2-\log8}{2}=-\log4 .
$$
因此右减左为 $\log(5/4)>0$，符合定理30.2。该直线不是 $T$ 的特征子空间，故完全等号不可能。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

$T$ 的前二阶主块 $\begin{pmatrix}4&1\\1&3\end{pmatrix}$ 正定（首主元四、行列式十一），而第三个对角元二，所以 $T>0$。第一种压缩的像由 $e_1,e_2$ 张成，在 $T$ 下不变，因此两种不等式均取等。第二种像由 $e_1,e_3$ 张成，$Te_1=4e_1+e_2$ 不在该像中，所以两种不等式均不取完全矩阵等号。但此处差矩阵可有非零核，例如沿 $e_3$ 方向取等，不能将非完全等号误说为差严格正定。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

共同特征基下，
$$
 \mathscr P(A,B)
 =\operatorname{diag}(2\log(2/1),\log(1/4))
 =\operatorname{diag}(2\log2,-\log4).
$$
两个特征值一正一负，因此不属于正半定或负半定锥。将输入同时乘 $c>0$ 后，两个标量 $a/b$ 比值不变，而各自乘数 $a$ 乘 $c$，故新透视矩阵恰为 $c\mathscr P(A,B)$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

$C_0^*C_0=1/2$，$C_1^*C_1=1/4+1/4=1/2$，所以和为一。压缩后的矩阵（标量）为
$$
 C_0^*T_0C_0+C_1^*T_1C_1=\frac12+\frac44+\frac94=\frac{15}4.
$$
(30.4) 左侧为 $-\log(15/4)$，右侧为
$-\frac14\log4-\frac14\log9=-\frac12\log6$。右减左为 $\log((15/4)/\sqrt6)>0$，因为 $(15/4)^2>6$。直和空间中的像向量有三个非零分量，而三个对应特征值 $1,4,9$ 不同，故像空间不变条件不成立，等号确实不取。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

对角计算得
$$
 D(A\Vert B)=\log(1/2)+3\log(3/2)
 =3\log3-4\log2 .
$$
由齐次性，$D(2A\Vert2B)=6\log3-8\log2$；逐项计算比例保持也得到同值。另取 $A=I_2$、$B=2I_2$，则 $D=-2\log2<0$，两输入的迹不同，故不与第三章的归一化非负性矛盾。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

等权混合后 $A=B=I_2/2$，左侧相对熵为零。两对原输入的相对熵相同，均为
$$
 \frac34\log(3/2)+\frac14\log(1/2)
 =\frac34\log3-\log2.
$$
这是右侧。各自 $A_i\ne B_i$ 且均为严格正定迹一态，故第三章引理3.2说明该数严格正（也可用 $3^3>2^4$ 验证），从而联合凸性严格。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

$n=2$ 时 $S=\begin{pmatrix}0&1\\1&0\end{pmatrix}$、$Z=\operatorname{diag}(1,-1)$，四项依次为
$$
 \begin{pmatrix}a&b\\c&d\end{pmatrix},\quad
 \begin{pmatrix}a&-b\\-c&d\end{pmatrix},\quad
 \begin{pmatrix}d&c\\b&a\end{pmatrix},\quad
 \begin{pmatrix}d&-c\\-b&a\end{pmatrix}.
$$
逐项相加除以四得 $(a+d)I_2/2$，恰为全迹（$m=1$ 情况的偏迹）乘归一化单位矩阵，验证 (31.5)。无需 $X$ 为正定。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

由张量积对数公式，
$$
 \log A-\log B=
 (\log A_0-\log B_0)\otimes I+
 I\otimes(\log C-\log E).
$$
乘 $A_0\otimes C$ 取迹，并使用张量积迹因子分解与 $\operatorname{tr}A_0=\operatorname{tr}C=1$，得到所需加法式。偏迹后相对熵为 $D(A_0\Vert B_0)$，故差额正是 $D(C\Vert E)\ge0$。第三章等号条件给出取等充要条件 $C=E$，这是仅针对所给独立乘积结构的条件。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

对迹一输入 $C,E$，张量积对数公式给 $S(C\otimes E)=S(C)+S(E)$，因为迹分解且两个迹均一。于是所给完全独立状态的 (31.7) 两侧都为 $S(\rho_U)+2S(\rho_V)+S(\rho_W)$，恰取等。如因子 $V$ 一维，其唯一归一矩阵为 $(1)$，熵为零；$\rho_{UVW}$ 可认同为两因子 $\rho_{UW}$，$\rho_{UV},\rho_{VW}$ 则分别对应 $\rho_U,\rho_W$。代入 (31.7) 得 $S(\rho_U)+S(\rho_W)\ge S(\rho_{UW})$，即普通次可加性。

</div>


## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

$A_1=B$，其支撑为第一坐标直线，故相容且 $D(A_1\Vert B)=0$；对每个 $\varepsilon$ 两个正定化矩阵相同，相对熵始终为零。$A_2$ 的支撑为整个二维空间，不包含于 $B$ 的支撑，故 $D(A_2\Vert B)=+\infty$。其正定化相对熵为
$$
 (1/2+\varepsilon)\log\frac{1/2+\varepsilon}{1+\varepsilon}
 +(1/2+\varepsilon)\log\frac{1/2+\varepsilon}{\varepsilon}.
$$
第一项有有限极限，第二项趋正无穷，核对 (32.1)。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

嵌入后得到 $\rho\oplus0,\sigma\oplus0$，在三维第三坐标都含零特征值，因而不再严格正定；但两者支撑均为前两个坐标的二维空间。在广义相对熵定义中，零块对 $\operatorname{tr}(A\log A)$ 和 $\operatorname{tr}(A\log B)$ 都无贡献，原二维块保持不变。因此 $D(\rho\oplus0\Vert\sigma\oplus0)=D(\rho\Vert\sigma)$，亦直接由等距不变性 (32.4) 得到。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

$\rho-\sigma=\operatorname{diag}(1/4,-1/4)$，故 $P=\operatorname{diag}(1,0)$，$p=3/4,q=1/2$，迹距离为 $1/4$。Pinsker 给 $D\ge2(1/4)^2=1/8$。实际相对熵等于 $(3/4)\log(3/2)+(1/4)\log(1/2)$，约为 $0.1308$，确大于 $1/8=0.125$。两者本就同一基下对角，故投影读数没有进一步损失相对熵。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

线性映射 $V:x\mapsto x\otimes e_1$ 满足 $V^*V=I$，并且 $V\rho V^*=\rho\otimes\tau$、$V\sigma V^*=\sigma\otimes\tau$。由引理32.3，相对熵保持。偏迹另一因子返回 $\rho,\sigma$（因 $\operatorname{tr}\tau=1$），故偏迹前后相对熵相同，(32.3) 取等。这里无需对秩一 $\tau$ 的零特征值非法地计算普通矩阵对数。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

$X$ 的特征值为 $\pm |c|$，因此 $\|X\|_1=2|c|$。对角部分全为零，故输出迹范数为零。当 $c\ne0$，确有严格收缩。该映射可写成 $X\mapsto P_1XP_1+P_2XP_2$（两个坐标投影），是 (32.5) 的具体情形。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

公共质量 $c=(1/3,1/3,1/6)$，总和 $5/6$，所以 $\varepsilon=1/6$。输入剩余质量仅在第一点为 $1/6$，输出剩余仅在第三点为 $1/6$，构造
$$
 \Gamma=\begin{pmatrix}1/3&0&1/6\\0&1/3&0\\0&0&1/6\end{pmatrix}.
$$
其行和为 $(1/2,1/3,1/6)$、列和为 $(1/3,1/3,1/3)$，非对角仅 $(1,3)$ 的质量 $1/6$，恰为不相等概率。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

两矩阵的有序谱都为 $(1,0)$，故 $\delta_{\rm spec}=0$ 且熵差零。另一方面 $\rho-\sigma=\operatorname{diag}(1,-1)$，迹范数二，$\delta=1$。所以 (33.1) 严格。它说明矩阵的迹距离不仅来自谱值不同，也可完全来自本征方向的不同。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

两矩阵差对角为 $1/10,-1/10$，故 $\delta=1/10$。熵差为
$$
 -\frac9{10}\log\frac9{10}-\frac1{10}\log\frac1{10}
       =h(1/10).
$$
因为 $d=2$，第一段上界为 $h(\delta)+\delta\log1=h(\delta)$，且 $\delta=0.1<1/2$，正好取等。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

$\rho-\sigma=\operatorname{diag}(2/3,-1/3,-1/3)$，所以迹距离 $\delta=2/3=1-1/3$。熵差 $\log3$（纯态熵零、均匀态熵 $\log3$）。第一段值为 $h(2/3)+(2/3)\log2=\log3$，第二段为 $\log3$，两段在这一点相接。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

谱差绝对值和不超过 $1/5$，故 $\delta_{\rm spec}\le1/10$。因为 $d=4$ 的递增区间为 $[0,3/4]$，(33.4) 给
$$
 |S(\rho)-S(\sigma)|\le h(1/10)+\frac1{10}\log3.
$$
仅用迹距离界 $\delta\le1/3$，由 (33.6) 得
$|S(\rho)-S(\sigma)|\le h(1/3)+(1/3)\log3$。
由于 $1/10<1/3<3/4$ 而该区间内函数严格递增，前者更紧。两者都是严格有效的上界，只是所依据的独立输入信息不同。

</div>


## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

$\bar\rho=I_2/2$，其两个本征值均为 $1/2$，故 $S(\bar\rho)=\log2$。各分量纯态熵均零，所以 $\chi=\log2$，而权重概率熵 $H(p)=\log2$。支撑是两个正交的一维空间，故取定理34.3的上界而非下界。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

平均态为 $\operatorname{diag}(2/3,1/3)$，所有分量自身熵零，故
$$
 \chi=-\tfrac23\log(2/3)-\tfrac13\log(1/3)
      =\log3-\tfrac23\log2<\log3=H(p).
$$
前两个正权标签的分量具有同一支撑，无法满足两两正交的取等条件；混合后不能完整保留区分这两个标签的信息。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

$aR=\operatorname{diag}(1/3,0)$，虽然它秩亏，但 $R$ 只在第一坐标上有支撑，因此
$\operatorname{tr}R\log B=\log(1/3)$、$\operatorname{tr}R\log(aR)=\log(1/3)$，差为零。
又 $(B-aR)R=\operatorname{diag}(0,2/3)\operatorname{diag}(1,0)=0$，与 (34.5) 的等号条件吻合。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

在 (34.11) 中 $4p(1-p)=1$，根号内为 $c^2=1/4$，故 $\lambda_+=3/4,\lambda_-=1/4$，于是 $\chi=h(1/4)$。这里两态既不同也不正交，所以由定理34.3严格有 $0<h(1/4)<\log2$，也可由二元熵在 $(0,1/2)$ 严格增加验证。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

由 (34.3) 与 Pinsker，
$$
 0=\chi=\sum_i p_iD(\rho_i\Vert\bar\rho)
                  \ge2\sum_i p_i\delta(\rho_i,\bar\rho)^2 .
$$
若 $p_i>0$ 则对应非负项必为零，故 $\rho_i=\bar\rho$，所有正权分量都相同。若某个 $p_i=0$，无论该分量如何，混合态及缺口都不包含它的信息，因此不能对其作相同断言。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

取标签与状态基按 $(1,0),(1,1),(2,0),(2,1)$ 排列，联合态为 $\operatorname{diag}(1/2,0,0,1/2)$，乘积参考态为 $I_4/4$，四个本征值均 $1/4$。相对熵的两个非零项各为 $(1/2)\log[(1/2)/(1/4)]=(1/2)\log2$，故和为 $\log2$。这与 $\chi=S(I_2/2)=\log2$ 一致。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

唯一结果在每种分量下概率均为一，$q_i=\bar q=(1)$。所以每个经典相对熵为零，$I(X;Y)=0$。除非 $\chi=0$（全部正权分量相同），这个测量不能达到 Holevo 上界，它事实上没有提供任何标签信息。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

由 (35.5)，准确差为 $D(I_2/2\Vert\sigma)$。两矩阵均为对角态，故
$$
 D(I_2/2\Vert\sigma)
 =\tfrac12\log(2/3)+\tfrac12\log2
 =\tfrac12\log(4/3)>0 .
$$
因此共同参考代价为 $\chi+\tfrac12\log(4/3)$，严格高于唯一中心 $\bar\rho$ 处的最小值。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

由 (35.7)，
$$
 \chi\ge 2\cdot\tfrac13\cdot\tfrac23\cdot(1/2)^2
        =\tfrac19 .
$$
该值是自然对数单位下的非平凡下界，不声称在给定迹距离时一定达到等号。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

固定等权给 $\bar\delta\le1/10$。在二维 $F_2(t)=h(t)$ 当 $0\le t\le1/2$，且在此区间单调增加。因此 (35.8) 给
$$
 |\chi-\widetilde\chi|
 \le h(1/10)+\tfrac12 h(1/10)+\tfrac12 h(1/10)
 =2h(1/10).
$$
熵连续性界来自有限概率谱的连续约定及迹距离比较，并未要求正定；所以允许某些分量本征值等于零。

</div>


## 第三十六章习题解答

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

压缩 $A=(1+9)/2=5$。取 $p=1/2$，左侧 $A^{1/2}=\sqrt5$；右侧 $V^*T^{1/2}V=(1+3)/2=2$。故 $\sqrt5>2$，严格满足凹性方向。等号不成立，因为 $(1,1)$ 张成的直线在 $T$ 下不变的条件不满足。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

左侧 $A^2=25$，右侧 $V^*T^2V=(1+81)/2=41$，因此右减左为 $16$。$TV(1)=(1,9)^{\mathsf T}/\sqrt2$，投影到 $V$ 的像上为 $5(1,1)^{\mathsf T}/\sqrt2$，剩余 $(-4,4)^{\mathsf T}/\sqrt2$，范数平方 $(16+16)/2=16$，与定理36.1 中的平方公式一致。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

取 $C_0=\sqrt t\,I,C_1=\sqrt{1-t}\,I$，则 $Vx=(\sqrt t\,x,\sqrt{1-t}\,x)$。共同压缩算子 $A=tT_0+(1-t)T_1$。由 (36.8) 的等号条件，全矩阵等号恰要求 $T_0C_0=C_0A$、$T_1C_1=C_1A$。两个标量权平方根均严格正，故等价于 $T_0=A=T_1$。若两矩阵相等，当然可反向验证所有幂 Jensen 不等式取等。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

因为矩阵对角，$Q_{1/2}=\sqrt{1\cdot4}+\sqrt{4\cdot1}=4$。$Q_2=1^2/4+4^2/1=65/4$。同时乘二后，$(2A)^p(2B)^{1-p}=2A^pB^{1-p}$，故两值分别加倍为 $8,65/2$，验证一次齐次性。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

由正定谱分解 $(A\otimes C)^p=A^p\otimes C^p$、$(B\otimes C)^{1-p}=B^{1-p}\otimes C^{1-p}$。相乘得 $(A^pB^{1-p})\otimes(C^p C^{1-p})=A^pB^{1-p}\otimes C$。张量积的迹为各因子迹的乘积，所以结论成立。这里不要求 $A,B$ 交换，只有共同张量因子 $C$ 的两个谱幂可直接相乘。

</div>

## 第三十七章习题解答

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

若两矩阵相等，则 $\rho^p\sigma^{1-p}=\rho$，迹为一，故 $Q_p=1$，对 $p\ne1$ 给 $D_p=0$，阶数一同样为零。两个谱基即使在简并特征子空间内选取不同，重叠非零也只能在相同特征值的子空间之间发生，所以 $a_i/b_j=1$，辅助变量 $Y=\log(a_i/b_j)$ 在所有正概率状态上为零。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

$Q_2=2[(2/3)^2+(1/3)^2]=10/9$，故 $D_2=\log(10/9)$。阶数一为
$D_1=(2/3)\log(4/3)+(1/3)\log(2/3)$。由严格参数单调性（两输入不相等）得 $D_2>D_1$；也可用代数核查指数化的三倍差：$\exp(3D_2-3D_1)=(10/9)^3/[(4/3)^2(2/3)]=1000/864>1$，所以差严格正。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

共同张量因子不变性 (37.7) 给 $Q_p(\rho,\sigma)=Q_p(\rho_0,\sigma_0)$，故 $D_p$ 相同（$p=1$ 时由连续延拓也相同）。偏迹后的两状态恰为 $\rho_0,\sigma_0$，因为 $\eta$ 迹一。所以忽略该共同独立因子时确实取等。这只是一种取等情形，并不说明所有数据处理取等输入都必须是此形式。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

共同酉平均保持每个原变换后的 $Q_p$ 值。$0<p<1$ 时联合凹性使平均后的 $Q_p$ 至少为原值；对数严格增加，但 $D_p$ 还乘负系数 $1/(p-1)$，所以方向反转使 $D_p$ 不增加。$1<p\le2$ 时联合凸性使 $Q_p$ 不增加，分母正，方向不反转，仍然得到 $D_p$ 不增加。两种不同的凸凹方向与分母符号正好匹配。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

第一状态特征向量为坐标基，第二状态特征向量为 Hadamard 矩阵的两列，所以全部 $w_{ij}=1/2>0$。允许的最大特征值比为 $a_{\max}/b_{\min}=(3/4)/(1/3)=9/4$。由 (37.10)，无穷阶 Petz 型散度极限为 $\log(9/4)$。因为所有重叠非零，任何谱值配对都出现在辅助概率矩中，包括上述取最大比的配对。

</div>


## 第三十八章习题解答

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

基 $F$ 的第 $(i,j)$ 个矩阵元经 $U_k$ 共轭后乘 $\omega^{(i-j)k}$，故平均系数 $d^{-1}\sum_{k=0}^{d-1}\omega^{(i-j)k}$ 对 $i=j$ 为一，对 $i\ne j$ 由有限几何和公式为零（这些差值的模小于 $d$）。因此平均后仅保留对角，与去相干映射一致。这个逐元素线性恒等式适用于任意复矩阵，不要求矩阵元彼此共轭。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

基相同则某重叠平方为一、其余不超过一，故 $c=1$，两组概率相同，(38.6) 变为 $2H(p)\ge S(\rho)$。若 $\rho$ 是该基一个向量的纯态，$H(p)=H(q)=S(\rho)=0$，所以恰取等；一般状态则不必等号。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

对任意固定 $j$，$\sum_i|\langle e_i,f_j\rangle|^2=1$，其中各项不超过 $c$，所以 $dc\ge1$。若 $c=1/d$，每列 $d$ 项各不超过 $1/d$ 且和为一，迫使每项为 $1/d$；反之若所有重叠平方为 $1/d$，则最大值就是该值。此时在 $E$ 基下对角的任意 $\rho$ 满足 $H(p)=S(\rho)$、$H(q)=\log d$，故 (38.6) 取等。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

在基 $E$ 下 $p=(1/2,1/3,1/6)$，所以 $H(p)=\tfrac12\log2+\tfrac13\log3+\tfrac16\log6=\tfrac23\log2+\tfrac12\log3$，也等于 $S(\rho)$。互无偏给 $q=(1/3,1/3,1/3)$，$H(q)=\log3$。熵和为 $\tfrac23\log2+\tfrac32\log3$，正等于 $\log3+S(\rho)$。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

重叠平方为 $\cos^2\theta,\sin^2\theta$ 两种，其中 $\cos^2\theta\ge\sin^2\theta$ 在指定区间内成立，故 $c=\cos^2\theta$。对于任何纯态，$S(\rho)=0$，(38.6) 给 $H(p)+H(q)\ge-\log(\cos^2\theta)=-2\log(\cos\theta)$；在 $\theta=\pi/4$ 得 $\log2$，在 $\theta=0$ 得零。

</div>

## 第三十九章习题解答

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

若 $\widehat\rho_i$ 的特征值是 $\lambda_{ij}$，则 $\sigma_{EB}$ 的对应块特征值是 $p_i\lambda_{ij}$。展开 $-\sum_{ij}p_i\lambda_{ij}\log(p_i\lambda_{ij})$，对正概率及正特征值项拆分对数，再用 $\sum_j\lambda_{ij}=1$，得 $H(p)+\sum_i p_i S(\widehat\rho_i)$。零特征值和零块都根据 $0\log0=0$ 不贡献，因此公式在奇异状态上保持成立。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

一维系统的唯一密度矩阵谱只有一个一，因此 $S(\rho_B)=0$；联合态识别为 $\rho_A$，$S(A|B)=S(\rho_A)$。两个基的条件熵分别为其对角概率的 Shannon 熵 $H(p),H(q)$，故 (39.7) 恰变为 $H(p)+H(q)\ge-\log c+S(\rho_A)$，即 (38.6)。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

第一因子投影到 $(e_1+e_2)/\sqrt2$ 后，第二因子的归一化条件向量为 $(g_1+g_2)/\sqrt2$；投影到 $(e_1-e_2)/\sqrt2$ 后为 $(g_1-g_2)/\sqrt2$。两者正交、各标签概率 $1/2$。因此块态熵为 $\log2$，$\rho_B=I/2$ 的熵也为 $\log2$，给 $H(F|B)=0$。原联合为纯态，故 $S(A|B)=0-\log2=-\log2$。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

经典相关态本来已在 $E$ 基下块对角，故 $\mathcal D_E\rho_{AB}=\rho_{AB}$。每个 $F$ 基标签对应块 $\sum_i(1/d)p_i|g_i\rangle\langle g_i|=\rho_B/d$，故 $\sigma_{FB}=(I_A/d)\otimes\rho_B$。张量积熵可加性给 $H(F|B)=\log d$；而 $E$ 去相干不改状态，原联合熵与边缘熵均为 $H(p)$，所以 $H(E|B)=S(A|B)=0$。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

若已经知道 $S(A|B)\ge0$，(39.7) 可丢弃这个非负项，得 $H(E|B)+H(F|B)\ge-\log c$。一般双部纯态的联合熵为零，所以 $S(A|B)=-S(\rho_B)$；只要边缘混合便严格负。例如第三题的纯态具有边缘熵 $\log2$，两个互无偏基的条件熵都可为零，所以不加假设的更强下界并不成立。

</div>
