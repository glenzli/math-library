# 第一百一十九章　Dolbeault–Serre 对偶与负线丛的消失

上一章用正曲率证明了某些带线丛的 $(n,q)$ 上同调消失。这并没有立刻回答负线丛的全纯截面与较低次数上同调如何变化。要将正曲率结果转换到对偶线丛，核心是 Serre 对偶的积分配对：互补复次数的形式，分别带有一个向量丛与其对偶，可以楔积并收缩成顶次形式。紧 Hermitian 流形上的调和代表使得这个配对不仅良定义，而且非退化。下面从这些分析工具直接建立对偶，并用它补足负线丛的消失结论。

## 119.1　带对偶丛形式的积分配对

设 $X$ 为紧致无边界复 $n$ 维流形，$E$ 为全纯向量丛，$E^*$ 为其全纯对偶。记 $\mathcal A^{p,q}(E)$ 为光滑 $E$-值 $(p,q)$ 形式。定义楔积时先将微分形式按原次序外积，再在纤维中施加 $E\otimes E^*\to\mathbb C$ 的自然配对，简记为 $\operatorname{ev}(\alpha\wedge\beta)$。

对于 $\bar\partial_E$ 闭的 $\alpha\in\mathcal A^{p,q}(E)$ 与 $\bar\partial_{E^*}$ 闭的 $\beta\in\mathcal A^{n-p,n-q}(E^*)$，定义
$$
      \mathcal S([\alpha],[\beta])
                    =\int_X\operatorname{ev}(\alpha\wedge\beta).
\tag{119.1}
$$
这是双线性的。若改变 $\alpha$ 的代表，加 $\bar\partial_E\gamma$，利用自然配对与 $\bar\partial$ 的相容性（在全纯对偶框架中就是普通乘积法则），有
$$
 \bar\partial\,\operatorname{ev}(\gamma\wedge\beta)
    =\operatorname{ev}(\bar\partial_E\gamma\wedge\beta)
          +(-1)^{p+q-1}\operatorname{ev}(\gamma\wedge\bar\partial_{E^*}\beta).
$$
后一项因闭性为零。被微分形式类型为 $(n,n-1)$，所以它的 $\partial$ 自动为零，$\bar\partial$ 导数就是全外微分，Stokes 给积分为零。对改变 $\beta$ 的代表做同样计算，利用 $\alpha$ 的闭性，得积分亦不变。因此 (119.1) 定义了
$$
            H^{p,q}_{\bar\partial}(X,E)\times
                          H^{n-p,n-q}_{\bar\partial}(X,E^*)\longrightarrow\mathbb C
$$
上的良定义配对。

## 119.2　调和代表证明非退化

给 $X$ 任选 Hermitian 度量，给 $E$ 任选 Hermitian 度量并给 $E^*$ 配对偶度量。定义共轭线性的点态 Hodge 对偶映射
$$
         *_E:\mathcal A^{p,q}(E)
                        \longrightarrow\mathcal A^{n-p,n-q}(E^*)
$$
使得
$$
                    \operatorname{ev}(\gamma\wedge *_E\alpha)
                             =\langle\gamma,\alpha\rangle\,dV
\tag{119.2}
$$
对同型的 $\gamma,\alpha$ 成立（内积约定对第一变量线性）。这是由点态楔积的非退化配对唯一确定的：在单位酉共框架和 $E$ 的单位框架中，每一个基形式对应它的互补外代数基元素及对偶纤维向量，乘一个使顶次形式成为 $dV$ 的相位与符号。因右侧对第二变量共轭线性，此映射自然是共轭线性的。特别地，积分 (119.2) 对 $\gamma=\alpha$ 给 $L^2$ 范数平方。

**命题 119.1（Dolbeault 形式的 Serre 对偶）。** 配对 (119.1) 非退化，从而有限维空间之间有自然线性对偶
$$
               H_{\bar\partial}^{p,q}(X,E)
                           \simeq H_{\bar\partial}^{n-p,n-q}(X,E^*)^* .
\tag{119.3}
$$

**证明。** 使用紧 Hermitian 流形上的 Dolbeault 椭圆 Hodge 定理（外部标准分析输入，同第118章）：每个类有唯一光滑调和代表，上同调有限维；调和代表满足 $\bar\partial_E\alpha=0$、$\bar\partial_E^*\alpha=0$。这里不要求度量 Kähler，因为 $\bar\partial_E$ 复形仍然椭圆且其 Laplace 型算子自伴。

取非零上同调类的调和代表 $\alpha\ne0$，令 $\beta=*_E\alpha$。若 $q=0$，则 $\beta$ 的反全纯次数已为 $n$，所以自动 $\bar\partial_{E^*}$ 闭。若 $q>0$，对每一个光滑 $E$-值 $(p,q-1)$ 形式 $\gamma$，用 (119.2) 积分得
$$
     \int_X\operatorname{ev}(\bar\partial_E\gamma\wedge\beta)
                    =\langle\bar\partial_E\gamma,\alpha\rangle_{L^2}
                    =\langle\gamma,\bar\partial_E^*\alpha\rangle_{L^2}=0.
$$
通过与 119.1 节相同的分部积分，这等价于对任意 $\gamma$ 有 $\int_X\operatorname{ev}(\gamma\wedge\bar\partial_{E^*}\beta)=0$（相差固定符号）。由于点态互补型形式的配对非退化，例如可用 (119.2) 为 $\bar\partial_{E^*}\beta$ 构造相应的互补测试形式，使积分为它的范数平方，所以它必为零。因此 $\beta$ 闭，定义对偶型的上同调类，且
$$
                    \int_X\operatorname{ev}(\alpha\wedge\beta)
                                       =\|\alpha\|_{L^2}^2>0.
$$
这证明非零第一因子总能找到一个第二因子使配对非零。交换 $E$ 与 $E^*$、互换 $p,q$ 与 $n-p,n-q$，应用完全相同的论证（楔积交换可能产生固定符号，非零性不受影响），得到第二因子也无非零零化元。有限维双线性配对在两边非退化，于是给出 (119.3)。证毕。

## 119.3　通常的层上同调形式与负线丛

取 $p=0$ 时，Dolbeault 定理将 (119.3) 中第一因子识别为 $H^q(X,E)$。另一边的 $(n,n-q)$ 值形式用典范丛扭转可识别为 $H^{n-q}(X,K_X\otimes E^*)$。于是得到通常的公式
$$
                         H^q(X,E)^*\simeq
                                       H^{n-q}(X,K_X\otimes E^*).
\tag{119.4}
$$

尤其设 $X$ 现在是紧 Kähler 流形，$L$ 为严格正线丛。应用 (119.4) 的 $E=L^{-1}$ 情形，得到
$$
                   H^q(X,L^{-1})^*
                         \simeq H^{n-q}(X,K_X\otimes L).
$$
第118章的 Kodaira 消失告诉我们，只要 $n-q>0$，右边为零，因此
$$
                             H^q(X,L^{-1})=0\qquad(0\le q<n).
\tag{119.5}
$$
特别地，负线丛没有非零全纯截面；而顶次上同调并不一定消失，它恰与 $K_X\otimes L$ 的全纯截面空间互为对偶。注意正线丛的 Kodaira 消失是对 $K_X\otimes L$ 的正次数而言，不能简单删去典范丛扭转。

## 119.4　射影空间上的另一条上同调计算路径

对 $\mathbb P^n$，第51–55章已经通过坐标及 Čech 计算研究了 $\mathcal O(k)$ 的上同调。用上面两个消失定理，也能重新理解其中的中间次数为什么没有上同调。已知 $K_{\mathbb P^n}=\mathcal O(-n-1)$，以及 $\mathcal O(d)$ 当 $d>0$ 为正线丛：

若 $k\ge0$，将 $\mathcal O(k)$ 写为 $K_X\otimes\mathcal O(k+n+1)$，后面因子为正，于是 $H^q(\mathbb P^n,\mathcal O(k))=0$ 对 $q>0$。

若 $k<0$，$\mathcal O(k)$ 是正线丛 $\mathcal O(-k)$ 的对偶，故由 (119.5)，$H^q=0$ 对 $q<n$。结合这两种情形可知对所有整数 $k$，中间次数 $0<q<n$ 一律消失。

对于顶次上同调，由 (119.4)，
$$
          H^n(\mathbb P^n,\mathcal O(k))^*
                            \simeq H^0(\mathbb P^n,\mathcal O(-k-n-1)).
\tag{119.6}
$$
右侧由齐次多项式的次数计算确定：若 $-k-n-1\ge0$，维数为 $\binom{-k-1}{n}$；否则为零。该结果与此前 Čech 计算相符，显示解析曲率估计和代数化的坐标上同调计算能够互相核对。

## 习题

<div data-mb-exercise="ch119-ex01">

**练习 119.1。** 对紧连通复 $n$ 维流形，取平凡线丛 $E=\mathcal O$，利用 (119.4) 在 $q=0$ 的情形证明 $H^n(X,K_X)$ 为一维。

</div>

<div data-mb-exercise="ch119-ex02">

**练习 119.2。** 在 $\mathbb P^1$ 上，对任意整数 $k$ 使用 (119.6) 计算 $h^1(\mathbb P^1,\mathcal O(k))$，分别说明 $k=-1,-2,-3$ 的结果。

</div>

<div data-mb-exercise="ch119-ex03">

**练习 119.3。** 在 $\mathbb P^2$ 上分别求 $\mathcal O(-3)$、$\mathcal O(-4)$、$\mathcal O(0)$ 的三个上同调维数 $h^0,h^1,h^2$（使用本章和以前的射影齐次多项式结论）。

</div>

<div data-mb-exercise="ch119-ex04">

**练习 119.4。** 在 119.2 节证明非退化时，为什么只需要证明 $*_E\alpha$ 是 $\bar\partial_{E^*}$ 闭，而不必再证明它是调和代表？请利用配对良定义性给出明确理由。

</div>

<div data-mb-exercise="ch119-ex05">

**练习 119.5。** 若 $X$ 紧 Kähler，$L$ 为正线丛，证明 $H^n(X,L^{-1})$ 的维数等于 $H^0(X,K_X\otimes L)$ 的维数。以 $X=\mathbb P^n,L=\mathcal O(n+1)$ 为例，说明负线丛的顶次上同调确实可能非零。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十九章)
