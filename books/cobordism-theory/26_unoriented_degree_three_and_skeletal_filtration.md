# 第二十六章　三维无定向配边与骨架滤过

闭三维流形忘掉映射以后，没有非零的无定向配边类。但同一个源放在目标空间里，仍可能有不能填掉的数据。一个是源的三维基本类落到了哪里，另一个是一张射影平面沿着目标中的闭路走了一圈。上一章可以在胞腔里用把手直接检查二维关系；从三维开始，我们用骨架谱序列给出可能项，再用实际流形与特征类证明这两项都能实现。

## 26.1 低维无定向配边系数群

以下同调和上同调均以 $\mathbb F_2$ 为系数，无定向基本类记为 $[M]_2$。已知 $\Omega^{\mathrm O}_0(*)=\mathbb F_2$、$\Omega^{\mathrm O}_1(*)=0$、$\Omega^{\mathrm O}_2(*)=\mathbb F_2[\mathbb RP^2]$。零维记点数奇偶，一维圆周能填圆盘，二维群由[第二十五章](25_unoriented_surface_bordism_and_mod_two_cycles.md)在点上的结论计算。所有无定向配边群都是 $\mathbb F_2$ 向量空间：同一映射的两份不交并是柱体的边界。

**命题 26.1（点上的三维系数为零）。** $\Omega^{\mathrm O}_3(*)=0$。

**证明。** 这里用两个标准输入：Thom 的 Stiefel–Whitney 数判别（闭流形无定向配边于零，当且仅当所有顶维 Stiefel–Whitney 数为零），以及 Wu 类公式 $w=Sq(v)$。Wu 类按 $\langle v_i\smile a,[M]_2\rangle=\langle Sq^i a,[M]_2\rangle$ 定义。由不稳定性，在三维 $v_i=0$ 对所有 $i\ge2$ 成立。于是 $w_1=v_1$、$w_2=Sq^1v_1=w_1^2$、$w_3=0$。再由 Cartan 公式，

$$
\langle w_1^3,[M]_2\rangle
=\langle Sq^1(w_1^2),[M]_2\rangle=0.
$$

三种可能的顶维数来自 $w_3,w_1w_2,w_1^3$，因而全为零。Thom 判别给结论。

## 26.2 骨架谱序列与扩张问题

取有限连通 CW 复形 $X$，以其 $p$ 维骨架 $X^p$ 定义滤过

$$
F_p\Omega_n^{\mathrm O}(X)=\operatorname{im}
\big(\Omega_n^{\mathrm O}(X^p)\longrightarrow\Omega_n^{\mathrm O}(X)\big).
$$

用无定向配边的 Atiyah–Hirzebruch 谱序列作为标准输入。其 $E^1_{p,q}=\Omega_{p+q}^{\mathrm O}(X^p,X^{p-1})$，逐个 $p$ 胞腔给出一份 $\Omega_q^{\mathrm O}(*)$；第一微分是胞腔边界。边界长正合列组织出的后续微分及终点是

$$
E^2_{p,q}=H_p(X;\Omega_q^{\mathrm O}(*)),\qquad
d_r:E^r_{p,q}\to E^r_{p-r,q+r-1},\qquad
E^\infty_{p,n-p}\cong F_p/F_{p-1}.
\tag{26.1}
$$

负 $p$ 或 $q$ 的项为零。谱序列对连续映射自然（可先取胞腔逼近）。基本类自然变换 $\rho_n[M,f]=f_*[M]_2$ 诱导谱序列到普通同调谱序列的映射，在 $q=0$ 行上是恒等，从而顶骨架商 $E^\infty_{n,0}$ 在 $H_n(X)$ 中的像正是 $\rho_n$ 的像。这个边缘映射记录映射穿过最高维目标胞腔的模二同调类；它不直接记录较低骨架上的流形数据。

总度数三的两个 $E^2$ 候选是 $(3,0)$ 的 $H_3(X)$ 与 $(1,2)$ 的 $H_1(X)$。$(3,0)$ 没有进来的高阶微分；出去的 $d_2$ 到零处，惟一还可能动它的是到 $(0,2)$ 的 $d_3$。到点的映射在 $E^3_{0,2}$ 上是同构：该项没有 $d_2$ 来去，且 $X$ 连通，故就是 $H_0(X;\mathbb F_2)\to H_0(*;\mathbb F_2)$。点上的 $E^3_{3,0}=0$，自然性迫使这个 $d_3$ 为零。因此 $\rho_3$ 满射。至于 $(1,2)$ 是否保留，下面用实际的几何代表来保证。

## 26.3 三维配边的两个自然坐标

**定理 26.2（三维无定向配边的两个坐标）。** 有自然同构

$$
\Omega_3^{\mathrm O}(X)\longrightarrow H_3(X)\oplus H_1(X),
\qquad [M,f]\longmapsto
\big(\rho_3[M,f],\,f_*(w_1(TM)^2\cap[M]_2)\big).
\tag{26.2}
$$

**证明。** 先说明第二坐标是配边不变量。若 $F:W\to X$ 延拓边界映射，边界包含 $i:\partial W\to W$ 满足 $T\partial W\oplus\mathbb R=i^*TW$。所以所用特征类是从 $W$ 限制来的；帽积的自然性与 $i_*[\partial W]_2=0$ 使其推到 $X$ 的同调类为零。基本类一项同理。两项都与对目标作连续映射的推前相容。

给定任一闭路 $\gamma:S^1\to X$，用源 $\mathbb RP^2\times S^1$ 及映射 $\gamma\circ\operatorname{pr}_2$。它的三维基本类推前为零，因为映射经一维空间；但是 $w_1^2$ 来自射影平面，并在其基本类上的值为一。帽积推前故正好是 $\gamma_*[S^1]_2$。有限条闭路的模二和代表任意 $H_1(X)$ 类，因而可以单独调整第二坐标。结合 $\rho_3$ 的满射性，(26.2) 满射。

由 (26.1)，总度数三的配边群维数至多为 $\dim H_3(X)+\dim H_1(X)$。满射到同样维数的目标，必是同构。还得到一个供下一章使用的结论：这些射影平面乘闭路的代表可让闭路落在 $X^1$ 内，故 $F_1$ 已含整份 $H_1(X)$。由于 $F_0$ 由零的三维点系数给出，$E^\infty_{1,2}$ 的维数就是 $\dim H_1(X)$，没有被潜在微分吃掉。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 从 Wu 类的定义验证三维时 $v_2=v_3=0$，写出三种顶维 Stiefel–Whitney 数各为何为零。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 给任意维数 $n$、任意切丛 Stiefel–Whitney 多项式 $P$。证明 $f_*(P(TM)\cap[M]_2)$ 在无定向配边中不变。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 取 $X=S^1\vee S^3$。计算 $\Omega_3^{\mathrm O}(X)$，并给出分别只贡献一个坐标的两个几何生成元。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 只使用 (26.1) 的双次数、低维系数及到点的自然性，逐项说明为什么 $E^2_{3,0}$ 在连通目标中完整保留。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 对目标 $T^2$，令源 $\mathbb RP^2\times S^1$ 投影到 $S^1$，再映成在两条环面方向上分别绕 $p,q$ 圈的闭路。求其配边坐标，并说明这些代表是否足以生成 $\Omega_3^{\mathrm O}(T^2)$。

</div>
