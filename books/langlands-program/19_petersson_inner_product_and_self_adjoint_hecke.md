# 第十九章　把一次 Hecke 求和搬到内积的另一侧

Fourier 系数告诉我们 Hecke 算子彼此交换，但交换的矩阵也可能没有一组共同的特征向量。要把这个问题解决，需要一个与模变换相容的正定内积。沿着基本域积分，再把求和中的每一项换元，才会看清哪个算子是伴随，以及为何行列式的归一化不能随意省略。

## 19.1　让两个变换因子正好消失

沿用[第十七章](17_modular_fundamental_domain_and_elliptic_stabilizers.md)的基本域 $\mathcal F$，本章用 $\Gamma=\mathrm{SL}_2(\mathbb Z)$；偶权时 $-I$ 作用平凡，不改变基本域。对 $z=x+iy$ 定义 $d\mu(z)=dx\,dy/y^2$。若 $A=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ 的实行列式 $\delta>0$，则
$$
\Im(Az)=\frac{\delta y}{|cz+d|^2},
\qquad
|(Az)'|^2=\frac{\delta^2}{|cz+d|^4}.
$$
实 Jacobian 是全纯导数模方，两个比率在 $d\mu$ 中抵消，所以 $d\mu(Az)=d\mu(z)$。

对同权的尖点形式 $f,g$ 定义 Petersson 内积，约定在第一个变元上线性：
$$
\langle f,g\rangle
=\int_{\mathcal F} f(z)\overline{g(z)}\,y^k\,d\mu(z).
\tag{19.1}
$$
乘因子 $(cz+d)^k$ 和其共轭的积，恰抵消 $\Im(\gamma z)^k/y^k$。因此被积密度对 $\Gamma$ 不变，不依赖基本域中如何选择重复的边界。尖点处 $f,g$ 都被 $Ce^{-2\pi y}$ 控制，而且高处域宽为一；所以积分高处由 $C\int_Y^\infty e^{-4\pi y}y^{k-2}\,dy$ 主控。低处的截断域紧，被积函数有界，因此绝对收敛。$\langle f,f\rangle$ 是非负实数，若 $f$ 非零，基本域的开内部不可能处处为零，故积分严格为正。

## 19.2　一次双陪集的换元

为使换元连行列式也能抵消，暂记
$$
(f\mathbin{\|_k}A)(z)
=(\det A)^{k/2}(cz+d)^{-k}f(Az).
$$
它是行列式为正的矩阵的右作用，和[第十三章](13_hecke_operators_and_coefficients.md)的 $|_k$ 只差一个正因子。对任意正实数 $t$，$f\|_k(tA)=f\|_k A$，其中分子因子增加 $t^k$，分母也增加 $t^k$。此外，若 $F,G$ 是任意两函数，配对密度恰满足
$$
(F\|_k A)(z)\overline{(G\|_k A)(z)}\,y^k\,d\mu(z)
=F(Az)\overline{G(Az)}\,\Im(Az)^k\,d\mu(Az).
\tag{19.2}
$$

对一个正行列式的整数矩阵 $A$，设
$$
H_A=\Gamma\cap A^{-1}\Gamma A,\qquad H'_A=A H_A A^{-1}=\Gamma\cap A\Gamma A^{-1}.
$$
记 $\mathcal T_A f=\sum_{u\in H_A\backslash\Gamma}f\|_k Au$。这是对双陪集 $\Gamma A\Gamma$ 的左陪集求和，因为 $Au_1,Au_2$ 同属一个左陪集，当且仅当 $u_1u_2^{-1}\in H_A$。该求和有限：$\Gamma A\Gamma$ 包含在行列式固定的整数矩阵集合 $\mathcal D_{\det A}$ 里，第十三章给出了后者有限个左陪集。对 $A^{-1}$，相同结论可用伴随矩阵 $A^\ast=(\det A)A^{-1}$ 代替，因为作用不变。

**命题 19.1（双陪集的伴随）。** 对 $f,g\in S_k$，有
$$
\langle \mathcal T_A f,g\rangle
=\langle f,\mathcal T_{A^{-1}}g\rangle.
\tag{19.3}
$$

**证明。** 选 $H_A\backslash\Gamma$ 的代表 $u$，则 $\bigcup_u u\mathcal F$（忽略测度为零的边界）是 $H_A$ 的基本域 $\mathcal F_{H_A}$。这是因为每个 $\Gamma$-轨道在 $\mathcal F$ 内部只有一份代表，而分解 $\gamma=hu$ 恰把这些轨道进一步分成 $H_A$-轨道。对第 $u$ 项用 (19.2) 换元 $w=uz$，并用 $g\|_k u=g$，得到
$$
\langle\mathcal T_A f,g\rangle
=\int_{\mathcal F_{H_A}}(f\|_k A)(w)\overline{g(w)}\,\Im(w)^k\,d\mu(w).
$$
将 $g$ 写成 $(g\|_k A^{-1})\|_k A$，再用 (19.2) 换元 $v=Aw$。积分区域变成 $A\mathcal F_{H_A}$，这是共轭群 $H'_A$ 的基本域；被积函数变成 $f(v)\overline{(g\|_k A^{-1})(v)}\,\Im(v)^k$。由于 $H'_A=\Gamma\cap(A^{-1})^{-1}\Gamma A^{-1}$，把它的基本域改写成 $\bigcup_{u'\in H'_A\backslash\Gamma}u'\mathcal F$，并逐片换回 $\mathcal F$，得到 (19.3)。被积密度对各自的小群不变。例如 $h'\in H'_A$ 时，$A^{-1}h'A\in\Gamma$，所以 $(g\|_k A^{-1})\|_k h'=g\|_k A^{-1}$。故换基本域等值。所有积分都绝对收敛：最初的有限和各项可把 $Au$ 左乘 $\Gamma$ 化为第十三章的上三角代表，于是仍有指数尖点衰减；最后的有限和对 $A^{-1}$ 用它的整数伴随矩阵同样检查。两次换元本身保持绝对值积分。

**推论 19.2（Hecke 算子的自伴性）。** 对全模群、偶权 $k$，每个 $T_n:S_k\to S_k$ 都关于 (19.1) 自伴。

**证明。** 第十三章的 $T_n$ 等于 $n^{k/2-1}$ 乘 $\sum_{A\in\Gamma\backslash\mathcal D_n}f\|_k A$：在每个项内恢复 $n^{k/2}$，合起来恰为原来的 $n^{k-1}$。把这有限和按双陪集分组，(19.3) 把每组换成逆矩阵的组；再用 $\|_k$ 对正数伸缩不变，把逆替换为 $A^\ast=nA^{-1}$。整数伴随矩阵将 $\mathcal D_n$ 双射到自身，且将 $\Gamma A\Gamma$ 送至 $\Gamma A^\ast\Gamma$，因为群元素的伴随矩阵就是逆元。于是所有伴随组重排成原来的有限和。整体常数为实数，故结论成立。

例如若 $T_n f=\lambda f$ 且 $f\ne0$，则 $\lambda\langle f,f\rangle=\bar\lambda\langle f,f\rangle$，所以 $\lambda$ 为实。若另一个向量在同一算子的特征值不同，它们的内积须为零。[下一章](20_orthogonal_hecke_eigenbasis_and_weight_twenty_four.md)将利用此性质实际求出一个二维尖点空间的共同特征基。

对照资料：[Andrew V. Sutherland，18.783 第25讲](https://math.mit.edu/classes/18.783/2015/LectureNotes25.pdf#page=7)。这里的自伴性证明明确使用全模群和所有行列式为 $n$ 的矩阵；提高级别后，须分别检查保留下来的双陪集及其伴随，不能照搬这一结论。

## 习题

[查看本章题解](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 直接用矩阵乘法核对 $\|_k$ 的右作用及其对正标量伸缩的不变性。以 $A=tI$ 为例，说明第十三章的 $|_k$ 在没有行列式因子时会多出什么倍数。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 假设权 $k=4$ 的两个尖点形式在 $y\ge Y\ge1$ 满足 $|f(z)|,|g(z)|\le C e^{-2\pi y}$。给出 (19.1) 高处部分的显式误差上界，不要只写指数阶。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 取 $A=\operatorname{diag}(p,1)$，$p$ 为素数。求 $H_A$、$H'_A$ 对矩阵条目的同余条件，并用 $\Gamma$ 对 $\mathbf P^1(\mathbf F_p)$ 的作用算 $[\Gamma:H_A]$。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 取 $A=\begin{pmatrix}2&1\\0&3\end{pmatrix}$，求其伴随矩阵及该伴随矩阵的上三角左陪集代表。说明这里取伴随为何不会改变 $f\|_k A^{-1}$ 的计算结果。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 若 $T_n$ 有两个归一化尖点特征形式 $f,g$，对应特征值 $\lambda\ne\mu$，证明对任何 $a,b\in\mathbb C$，
$$
\|af+bg\|^2=|a|^2\|f\|^2+|b|^2\|g\|^2,
$$
范数由 (19.1) 给出。指出为何不能把「形式归一化」理解成范数为一。

</div>
