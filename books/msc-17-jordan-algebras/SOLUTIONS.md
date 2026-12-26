# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 的解答。** 将两个对称乘积都展开，再约去同号的相同项，给出
$$
4\big((a\circ b)\circ c-a\circ(b\circ c)\big)
=bac+cab-acb-bca=b(ac-ca)-(ac-ca)b .
$$
所以括号差是所述双交换子的四分之一。对 $a=b=E_{11}$、$c=E_{12}$，$[a,c]_{\rm ass}=E_{12}$，再与 $b$ 取交换子仍得 $E_{12}$，故括号差为 $E_{12}/4\ne0$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 的解答。** 在 Jordan 恒等式中取 $x=y=a$。左式为 $b^2=\kappa a$，右式为 $a\circ(b\circ a)=0$，故必要条件为 $\kappa=0$。此时所有两项的积都在 $Fb$ 中，而 $b$ 与每个元素的积都为零。所以三个元素无论采取何种括法，乘积均为零，代数结合，因而也满足 Jordan 恒等式。这时 $a^1=a$，$a^2=b$，且 $a^n=0$ 对 $n\ge3$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 的解答。** 给定规则在两个张量因子上分别双线性，并与 $F$-平衡关系相容，所以给出交换的 $K$-双线性乘法。记 $C(x)=[L_{x^2},L_x]$。任给 $z\in K\otimes_F J$，可写为有限和 $z=\sum_i a_i\otimes x_i$，其中 $a_i\in K$、$x_i\in J$。$L_{1\otimes x_i}$ 是 $L_{x_i}$ 的标量扩张，因此展开 $C(z)$ 时，可将每个算子系数写成原代数上算子的标量扩张。

具体地，$a_i^3$ 的系数是 $C(x_i)=0$，$a_i^2a_j$ 的系数是引理 1.2 中的 $A(x_i,x_j)=0$。当 $i,j,k$ 互异，$a_i a_j a_k$ 的系数为
$$
2\big([L_{x_i\circ x_j},L_{x_k}]
      +[L_{x_i\circ x_k},L_{x_j}]
      +[L_{x_j\circ x_k},L_{x_i}]\big).
$$
这个算子等于 $C(x_i+x_j+x_k)$ 减去三项两变量和的 $C$、再加回三项单变量的 $C$。直接展开可见，每个只涉及一个或两个向量的项都消去，只剩显示的三项。因这些 $C$ 都为零，三变量系数也为零。这穷尽了三次展开的所有项，所以 $C(z)=0$。证明使用 $J$ 上的实际代值等式来证明混合系数为零，适用于有限域的扩张。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 的解答。** 有 $I=e_++e_-$、$x=e_+-e_-$。因为 $e_\pm$ 幂等且两者的积为零，对每个 $n\ge0$，$x^n=e_++(-1)^n e_-$。对任意多项式线性组合，得到 $f(x)=f(1)e_++f(-1)e_-$。两个取值均非零时，所求逆元为 $f(1)^{-1}e_++f(-1)^{-1}e_-$。若其中一个取值为零，则与任何 $c_+e_++c_-e_-$ 相乘，结果在对应坐标上都为零，无法等于具有两项坐标 $1$ 的单位 $I$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 的解答。** 若用 $x+i,y+j$ 替换代表元，其中 $i,j\in I$，则乘积之差为 $x\circ j+i\circ y+i\circ j\in I$。因此 $(x+I)\circ(y+I)=(x\circ y)+I$ 良定义。双线性、交换性和 Jordan 恒等式都可用代表元计算，故在商上成立。对题中的非对角子空间，$E_{12},E_{21}$ 都在其中，但 $E_{12}\circ E_{21}=(E_{11}+E_{22})/2$ 不在其中。所以该空间不是理想。如果用它取商，两个代表零的非对角矩阵相乘会得到非零类，乘法不良定义。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 的解答。** 由投影多项式，
$$
y_1=2T^2y-Ty,\qquad y_{1/2}=4Ty-4T^2y,\qquad
y_0=y-3Ty+2T^2y .
$$
在给定矩阵中，
$$
Ty=\begin{pmatrix}2&2\\3&0\end{pmatrix},\qquad
T^2y=\begin{pmatrix}2&1\\3/2&0\end{pmatrix}.
$$
所以 $y_1=2E_{11}$、$y_{1/2}=4E_{12}+6E_{21}$、$y_0=8E_{22}$。$T$ 分别保持左上角、将两个交叉格减半、杀掉右下角，因此它们确实有特征值 $1,1/2,0$ 且和为 $y$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 的解答。** 对 $x=e,y=f$，引理 1.2 的 $A=0$ 给 $[L_e,L_f]+2[L_{e\circ f},L_e]=0$，由于 $e\circ f=0$，得 $[L_e,L_f]=0$。所以每个 $L_e$ 特征空间受 $L_f$ 保持，并且 $L_f$ 的三个多项式投影也保持它。将每个 $L_e$ 特征空间再按这三个投影分解，就得到共同特征空间的直和。

在矩阵例中，对 $k=1,2$ 有 $E_{kk}\circ E_{ij}=(\delta_{ki}+\delta_{kj})E_{ij}/2$。由此得到下表，特征值按 $L_e,L_f$ 排列。

| 共同特征值 | 基 |
| --- | --- |
| $(1,0)$ | $E_{11}$ |
| $(0,1)$ | $E_{22}$ |
| $(0,0)$ | $E_{33}$ |
| $(1/2,1/2)$ | $E_{12},E_{21}$ |
| $(1/2,0)$ | $E_{13},E_{31}$ |
| $(0,1/2)$ | $E_{23},E_{32}$ |

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 的解答。** 两端各自是子代数，且 $J_1(e)\circ J_0(e)=0$，所以 $(a,b)\mapsto a+b$ 从 $J_1(e)\times J_0(e)$ 到它们的直和是代数同构。如果 $J_{1/2}(e)=0$，则该直和为 $J$，且 $[L_e,L_u]=0$ 在两个端点上都成立，按 $u$ 的线性性，它对所有 $u$ 成立。反之，若有非零 $u\in J_{1/2}(e)$，令 $T=L_e$，则
$$
[T,L_u](e)=T^2u-Tu=(1/4-1/2)u=-u/4\ne0 .
$$
因此当 $L_e$ 与所有左乘交换时，中间空间必为零。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 的解答。** 因 $e^2=e$、$e\circ u=u/2$，有 $(e+u)^2=e+u+u^2$，所以 $e+u$ 幂等当且仅当 $u^2=0$。若 $u=E_{12}$，则 $u^2=0$，故 $(E_{11}+E_{12})^2=E_{11}+E_{12}$。若 $u=E_{12}+E_{21}$，则 $u^2=E_{11}+E_{22}$，所以
$$
(E_{11}+E_{12}+E_{21})^2=2E_{11}+E_{12}+E_{21}+E_{22}.
$$
后一结果与原矩阵有非零的差 $I_2$，故该和不是幂等元。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 的解答。** 写 $x=x_1+x_{1/2}+x_0$，对 $y$ 也作同样分解。由 Peirce 乘法表，
$$
P_1(x\circ y)=x_1\circ y_1+P_1(x_{1/2}\circ y_{1/2}) .
$$
因此题中的条件充分，且取 $x,y$ 都在中间空间便知它必要。取 $u=E_{12}+E_{21}$，则 $P_1u=0$、$u^2=I_2$、$P_1(u^2)=E_{11}\ne0$。所以这个压缩不保持乘法。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 的解答。** 特征值 $3,1,-1$ 分别对应单位特征向量 $(1,1,0)^{\mathsf T}/\sqrt{2}$、$(1,-1,0)^{\mathsf T}/\sqrt{2}$、$(0,0,1)^{\mathsf T}$。以向量和其转置作乘积，得到
$$
P_3=\tfrac12\begin{pmatrix}1&1&0\\1&1&0\\0&0&0\end{pmatrix},
\qquad
P_1=\tfrac12\begin{pmatrix}1&-1&0\\-1&1&0\\0&0&0\end{pmatrix},
\qquad P_{-1}=E_{33}.
$$
$P_1$ 也等于 $-\tfrac14(X-3I_3)(X+I_3)$，因为该多项式在 $1$ 处取 $1$，在 $3,-1$ 处取 $0$。因此
$$
X^2=9P_3+P_1+P_{-1}=\begin{pmatrix}5&4&0\\4&5&0\\0&0&1\end{pmatrix}.
$$
$X$ 有特征值 $-1$，故不半正定。$X^2$ 的特征值都是正数，故正定，尤其半正定。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 的解答。** $J_1(e)$ 是仅左上方块可非零的对称矩阵，$J_0(e)$ 是仅右下方块可非零的对称矩阵，两者都同构于 $\operatorname{Sym}_2(\mathbb R)$ 作为向量空间，各有维数 $3$。$J_{1/2}(e)$ 的对角方块全为零，右上方块可取任意 $2$ 阶矩阵，左下方块由转置决定，故维数 $4$。对题给的 $Y$，其平方为 $\operatorname{diag}(BB^{\mathsf T},B^{\mathsf T}B)$，两个方块分别是
$$
BB^{\mathsf T}=\begin{pmatrix}5&2\\2&1\end{pmatrix},
\qquad
B^{\mathsf T}B=\begin{pmatrix}1&2\\2&5\end{pmatrix}.
$$
所以它们分别嵌入左上、右下方块，即为两个端点分量。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 的解答。** 任意这样的平方根 $R$ 都与 $X=R^2$ 交换，所以保持 $X$ 的两个特征空间。它在二维空间上的限制为 $2S$，其中 $S$ 对称且 $S^2=I_2$。由实对称谱分解，$S=Q\operatorname{diag}(\sigma_1,\sigma_2)Q^{\mathsf T}$，$Q$ 为任意正交 $2$ 阶矩阵，$\sigma_i\in\{1,-1\}$。在特征值 $1$ 的直线上，$R$ 只能是乘 $\epsilon\in\{1,-1\}$。所以所有解为
$$
R=\operatorname{diag}(2S,\epsilon)
$$
且每个这样的矩阵平方确为 $X$。半正定需要 $\sigma_1=\sigma_2=\epsilon=1$，故唯一半正定根是 $\operatorname{diag}(2,2,1)$。例如取 $S=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，可得到在原坐标下含非对角元的平方根。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 的解答。** 对 $Y=\begin{pmatrix}a&b\\b&c\end{pmatrix}$，$U_XY=XYX=4aE_{11}$。因此像为 $\mathbb R E_{11}$，核是所有满足 $a=0$ 的对称矩阵。半正定的 $Y$ 必有 $a\ge0$，而每个 $tE_{11}$（$t\ge0$）都由半正定的 $(t/4)E_{11}$ 映出，所以平方锥的像是这条非负射线。$U_X(I_2)=4E_{11}$，它与 $E_{22}$ 的积为零，故不是 $J$ 的单位。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 的解答。** 若 $X,Y$ 共用一副标架 $P_i$，则 $P_iP_j=0$ 对 $i\ne j$，且 $P_i^2=P_i$。写 $X=\sum_i\lambda_iP_i$、$Y=\sum_i\mu_iP_i$，可得 $XY=YX=\sum_i\lambda_i\mu_iP_i$。反过来，若 $XY=YX$，则 $Y$ 保持 $X$ 的各个特征空间，因为 $Xv=\lambda v$ 蕴含 $X(Yv)=\lambda Yv$。$Y$ 在每个这样的空间上仍为实自伴算子，可取一组正交归一的特征向量基。合并各空间的基得共同特征向量基，相应的秩一投影构成共同标架。对给定的 $X,Y$ 有 $XY=E_{12}$、$YX=E_{21}$，故不存在共同标架。

</div>
