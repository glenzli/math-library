# 第十三章　正负两团谱，怎样一起控制 MINRES 的收敛

只看不定矩阵最大的特征值有多大，无法判断 MINRES 会走多少步。对最小残差多项式来说，零在两团谱之间有多大间隔同样重要：一个取值在零处固定为一的多项式，要同时压低正负两侧的值。本章先把这两侧折到同一个区间，再说明为什么选择正定预条件器时，可以压紧谱的绝对值而不必改变正负惯性。

## 13.1 正负谱的共同障碍在零附近

**定理 13.1（两个对称谱区间）。** 设 $A$ 为实对称矩阵，其谱落在 $[-\beta,-\alpha]\cup[\alpha,\beta]$，其中 $0<\alpha<\beta$。精确算术下，第 $k$ 步 MINRES 满足
$$
\|r_k\|_2\le
2\left(\frac{\beta-\alpha}{\beta+\alpha}\right)^{\lfloor k/2\rfloor}\|r_0\|_2.
\tag{13.1}
$$
若已在更早步求得精确解，后续将残差视为零。

**证明。** 依据第十二章的多项式表述与正交谱分解，任意 $\deg p\le k$、$p(0)=1$ 的多项式给候选残差 $p(A)r_0$，其范数至多是谱上 $|p|$ 的最大值乘 $\|r_0\|_2$。取 $j=\lfloor k/2\rfloor$，用偶多项式 $p(s)=q(s^2)$，把两个谱区间一起送进 $[\alpha^2,\beta^2]$。令 $T_j$ 为第一类 Chebyshev 多项式，取
$$
q(z)=\frac{T_j\!\left((\beta^2+\alpha^2-2z)/(\beta^2-\alpha^2)\right)}
           {T_j\!\left((\beta^2+\alpha^2)/(\beta^2-\alpha^2)\right)}.
\tag{13.2}
$$
分子参数在所需的区间内落于 $[-1,1]$，由 $T_j(\cos\theta)=\cos(j\theta)$，分子绝对值不超过一；零点处恰有 $q(0)=1$。若 $x>1$，三项递推给
$T_j(x)=((x+\sqrt{x^2-1})^j+(x-\sqrt{x^2-1})^j)/2$，可用初值 $T_0=1,T_1=x$ 验证。对分母的 $x=(\beta^2+\alpha^2)/(\beta^2-\alpha^2)$，有 $x+\sqrt{x^2-1}=(\beta+\alpha)/(\beta-\alpha)$。舍去分母第二个正项便得（13.1）。

这个界没有使用两团谱中具体有几个点。若实际特征值高度聚集或很少，直接给这些点设零的多项式会更好。指数中的 $\lfloor k/2\rfloor$ 也不是说每一步都必须停一下：它只反映本证明用偶多项式成对处理正负两侧。

## 13.2 为什么预条件器仍选正定

设 $M$ 对称正定。用 $y=M^{1/2}x$ 作变量代换，等价方程成为
$$
\widehat A y=\widehat b,\qquad
\widehat A=M^{-1/2}AM^{-1/2},\quad \widehat b=M^{-1/2}b .
$$
这个变换保留对称性；又是合同变换，不改变正、负、零特征值的个数（两边二次型由可逆变量代换对应，其最大正、负子空间维数相同）。仅左乘 $M^{-1}$ 后一般没有欧氏对称性，不能还把普通 Lanczos 的三项关系直接套上去。

在变换后的方程上作 MINRES，最小化的是 $\|M^{-1/2}(b-Ax)\|_2$。它等于原残差的 $M^{-1}$ 范数，并非原欧氏残差。若需报告原范数，可以直接重算，或使用 $\|r\|_2\le\sqrt{\lambda_{\max}(M)}\,\|M^{-1/2}r\|_2$；量的名称和停机标准应当一致。

## 13.3 绝对值预条件到底改善了什么

设 $A$ 可逆，按正交谱分解定义 $|A|$，即把每个特征值换成其绝对值。若 $M=|A|$，则 $\widehat A=\operatorname{sign}(A)$ 的谱只有 $-1$ 与 $1$ 两种可能，用 $p(s)=1-s^2$ 可知至多两步消尽残差。但显式求 $|A|$ 可能和原问题同样昂贵，因此更重要的是近似满足什么条件。

**定理 13.2（近似绝对值的谱界）。** 若有 $0<c\le C$ 满足 $c|A|\preceq M\preceq C|A|$，则
$$
\operatorname{spec}(\widehat A)\subset [-1/c,-1/C]\cup[1/C,1/c].
\tag{13.3}
$$
这里 $\preceq$ 比的是二次型，不要求 $A$ 与 $M$ 可交换。因此可用（13.1）给变换后残差一个只依赖 $C/c$ 的界。

**证明。** 因 $-|A|\preceq A\preceq |A|$，用 $M^{-1/2}$ 作合同，再由 $c|A|\preceq M$ 得 $-I/c\preceq\widehat A\preceq I/c$；故最大绝对特征值不超过 $1/c$。为避开零，令 $J=\operatorname{sign}(A)$、$D=|A|^{-1/2}M^{1/2}$，则
$$
\widehat A^{-1}=D^{\mathsf T}JD,\qquad
DD^{\mathsf T}=|A|^{-1/2} M |A|^{-1/2}\preceq CI.
$$
因 $J$ 正交，$\|\widehat A^{-1}\|_2\le\|D\|_2^2\le C$，故 $\widehat A$ 的最小绝对特征值至少 $1/C$。合并给（13.3）。若 $c=C$，两侧只剩两个点，直接用二次残差多项式即可；否则代 $\alpha=1/C,\beta=1/c$ 入（13.1）。有关可实施的绝对值预条件近似，参见 [Vecharynski 与 Knyazev 的原论文](https://doi.org/10.1137/120886686)。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**13.1** 取 $A=\operatorname{diag}(-9,-1,2,8)$。只用两个对称区间的界，给出使相对残差不超过 $10^{-3}$ 的步数；再说明实际在精确算术下至多需要多少步，为什么二者并不矛盾。

</div>

<div data-mb-exercise="ch13-ex02">

**13.2** 取 $M=\operatorname{diag}(1,100)$、$r=(0,1)^{\mathsf T}$、$b=(1,0)^{\mathsf T}$。比较两个范数下 $\|r\|/\|b\|$，并证明 $\sqrt{\lambda_{\max}(M)/\lambda_{\min}(M)}$ 作为两种相对残差之间的统一转换因子在本例取等。

</div>

<div data-mb-exercise="ch13-ex03">

**13.3** 取 $A=\operatorname{diag}(2,-1)$、$M=\begin{pmatrix}2&1/2\\1/2&1\end{pmatrix}$。求可取的最紧 $c,C$ 并求广义矩阵对 $(A,M)$ 的两个特征值。核对（13.3），不要假定这两个矩阵可交换。

</div>

<div data-mb-exercise="ch13-ex04">

**13.4** 对 $A_\epsilon=\operatorname{diag}(-1,\epsilon,1)$、$M_\epsilon=\operatorname{diag}(1,\epsilon^p,1)$，其中 $0<\epsilon<1$、$p$ 为实数，求变换后的谱。哪种 $p$ 给出与 $\epsilon$ 无关的对称谱区间比例？对应的有限步收敛怎样直接看出来？

</div>

<div data-mb-exercise="ch13-ex05">

**13.5** 在整个对称集合 $[-\beta,-\alpha]\cup[\alpha,\beta]$ 上，在 $\deg p\le2j+1$、$p(0)=1$ 的多项式中最小化最大模。证明（13.2）给的偶多项式在这个区间问题中已达到最优；提示：先用偶部分替代，再比较 Chebyshev 的 $j+1$ 个交替极值点。

</div>
