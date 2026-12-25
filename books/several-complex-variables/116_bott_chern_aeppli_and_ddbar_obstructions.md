# 第一百一十六章　Bott–Chern、Aeppli 上同调与 ddᶜ 障碍

在紧 Kähler 流形中，$dd^c$ 引理强有力地联系了 de Rham、Dolbeault 和混合二阶导数。然而在 Hopf 这类非 Kähler 流形上，即使一个形式全微分恰当，也不一定能写成全纯与反全纯导数的复合。为了精确记录这种区别，可以直接在双复形中定义 Bott–Chern 和 Aeppli 上同调。它们有相反的闭性与商空间条件，并且可以通过积分相配对。Gauduchon 形式提供的积分分部关系，恰能用来构造 ddᶜ 引理失败的具体证据。

## 116.1　双复形的两种商

设 $X$ 为复流形，$\mathcal A^{p,q}$ 为全局光滑 $(p,q)$ 形式空间，约定有任意一个指标为负的空间是零。使用 $\partial^2=\bar\partial^2=0$、$\partial\bar\partial=-\bar\partial\partial$。定义 Bott–Chern 上同调为
$$
 H^{p,q}_{BC}(X)=
       \frac{\{\alpha\in\mathcal A^{p,q}:\partial\alpha=0,\
                                                \bar\partial\alpha=0\}}
                         {\partial\bar\partial\mathcal A^{p-1,q-1}} .
\tag{116.1}
$$
分母确实落在分子中，因为 $\partial(\partial\bar\partial\eta)=0$，而 $\bar\partial\partial\bar\partial\eta=-\partial\bar\partial^2\eta=0$。定义 Aeppli 上同调为
$$
 H^{p,q}_{A}(X)=
       \frac{\{\beta\in\mathcal A^{p,q}:\partial\bar\partial\beta=0\}}
                         {\partial\mathcal A^{p-1,q}+\bar\partial\mathcal A^{p,q-1}} .
\tag{116.2}
$$
分母也落在分子中，由 $\partial\bar\partial\partial=0$、$\partial\bar\partial^2=0$ 即可。Bott–Chern 要求两种一阶闭性，再模去复合二阶导；Aeppli 只要求复合二阶闭性，却模去两种一阶导数的和。

因为类型不同，一个纯型形式 $d$ 闭当且仅当 $\partial$ 与 $\bar\partial$ 都闭。又 $\partial\bar\partial\eta=d(\bar\partial\eta)=\bar\partial(-\partial\eta)$，所以从 Bott–Chern 类取同一个代表，可定义自然映射
$$
       H^{p,q}_{BC}\longrightarrow H_{\rm dR}^{p+q}(X,\mathbb C),
      \qquad H^{p,q}_{BC}\longrightarrow H^{p,q}_{\bar\partial}.
\tag{116.3}
$$
同样，$\bar\partial$ 闭形式也 $\partial\bar\partial$ 闭，且 $\bar\partial$ 边界在 Aeppli 的分母内，所以有 $H^{p,q}_{\bar\partial}\to H^{p,q}_A$。将两个箭头复合，便是直接以 Bott–Chern 代表得到 Aeppli 类的自然映射。这些映射都有明确代表层面的定义，但在一般复流形上并不意味着它们是同构。

## 116.2　紧流形上的积分配对

现设 $X$ 为紧致复 $n$ 维无边界流形。对 $\alpha$ 为 $(p,q)$ Bott–Chern 代表、$\beta$ 为 $(n-p,n-q)$ Aeppli 代表，定义
$$
             \mathcal P([\alpha]_{BC},[\beta]_A)
                                  =\int_X\alpha\wedge\beta .
\tag{116.4}
$$
首先，改变 $\alpha$ 的代表，即加 $\partial\bar\partial\eta$，由两次 Stokes 可将 $\partial,\bar\partial$ 移到 $\beta$ 上（可能出现次数符号，但最后乘的是零 $\partial\bar\partial\beta$），因此积分不变。其次，改变 $\beta$ 的代表，加 $\partial u+\bar\partial v$。由于 $\partial\alpha=\bar\partial\alpha=0$，对 $\partial(\alpha\wedge u)$ 与 $\bar\partial(\alpha\wedge v)$ 用 Stokes 即得新增积分均为零。因此 (116.4) 良定义，是双线性配对。

这里只从积分分部证明了配对独立于代表。一般紧复流形中还可用 Bott–Chern 与 Aeppli 的椭圆调和代表理论证明适当的对偶性与有限维性；本章没有以该深层结论为前提，也没有仅从良定义就宣称非退化。

这种配对与 Gauduchon 条件特别相容：若 $\omega$ 是紧复流形上的 Gauduchon 形式（$n\ge2$），则 $\omega^{n-1}$ 定义一个 $(n-1,n-1)$ Aeppli 类，因条件恰为 $\partial\bar\partial(\omega^{n-1})=0$。对任意非零光滑半正定闭 $(1,1)$ 形式 $T$（至少在某处非零），顶次形式 $T\wedge\omega^{n-1}$ 非负且在半正定矩阵非零处严格正，所以
$$
                            \int_X T\wedge\omega^{n-1}>0.
\tag{116.5}
$$
因此 $T$ 的 Bott–Chern 类与 $\omega^{n-1}$ 的 Aeppli 类均非零。这给出不需先计算全部上同调群就能证明类非零的具体判据。

## 116.3　Hopf 流形上 ddᶜ 引理的失败

在第114章的 Hopf 流形 $X_q$（$n\ge2$）上，记 $\alpha=\mathcal D\log t$（$t=\|z\|^2$），这是良定义的全局闭实半正定 $(1,1)$ 形式，处处秩为 $n-1$。因为 $d^c\log t$ 在伸缩下不变，故 $\alpha=(4\pi)^{-1}d(d^c\log t)$ 在商空间上为 de Rham 精确形式。
另一方面，$\omega_H$ 满足 Gauduchon 条件（第115章），故 (116.5) 给
$$
                             \int_{X_q}\alpha\wedge\omega_H^{n-1}>0 .
$$
如果 $\alpha=\partial\bar\partial f$ 对某个全局光滑复函数 $f$ 成立，则 (116.4) 的良定义性会使该积分为零（$\omega_H^{n-1}$ 为 Aeppli 闭）；矛盾。因此
$$
                   0\ne[\alpha]_{BC}
                       \longmapsto0\quad\text{于 }H_{\rm dR}^2(X_q,\mathbb C).
\tag{116.6}
$$
这构成第六十八章 ddᶜ 引理在一般紧 Hermitian 流形上失效的一个显式反例。引理需要的不是流形上存在复结构而已，Kähler 条件在其证明中承担了不可省略的角色。

对于紧 Kähler 流形，第六十八章的引理则证明 (116.3) 中第一个映射是单射：纯型 $\alpha$ 若 $d$ 闭且 $d$ 精确，则为 $\partial\bar\partial$ 精确，因而 Bott–Chern 类为零。这恰是 Hopf 反例中失去的性质。相关上同调理论能进一步测量不同非 Kähler 模型中的缺陷，但此处仅利用已经证明的判据给出明确的非零核类。

## 习题

<div data-mb-exercise="ch116-ex01">

**练习 116.1。** 不使用 Kähler 假设，证明 Bott–Chern 到 Dolbeault 再到 Aeppli 的自然映射是良定义的，并解释为什么从任意 Aeppli 代表反向得到 Dolbeault 类通常不成立。

</div>

<div data-mb-exercise="ch116-ex02">

**练习 116.2。** 对紧连通复流形求 $H^{0,0}_{BC}$，再求 $H^{0,0}_A$。第二问可用局部 pluriharmonic 与紧致性。

</div>

<div data-mb-exercise="ch116-ex03">

**练习 116.3。** 设紧复流形上有 Gauduchon 形式 $\omega$。证明其 $(n-1,n-1)$ Aeppli 类在存在一个非零闭半正定 $(1,1)$ 形式时一定非零。

</div>

<div data-mb-exercise="ch116-ex04">

**练习 116.4。** 在 Hopf 流形中直接计算 $\alpha=\mathcal D\log t$ 相对于 $\omega_H=t^{-1}\beta$ 的迹，说明 $\alpha\wedge\omega_H^{n-1}=(n-1)\omega_H^n/n$。由此再次验证相应 Bott–Chern/Aeppli 配对非零。

</div>

<div data-mb-exercise="ch116-ex05">

**练习 116.5。** 在 Hopf 流形上，证明 $\alpha$ 不可能是任何全局光滑实函数的 $\mathcal D$ 导数，即使它是普通 de Rham 精确形式。直接使用 Gauduchon 积分恒等式，不预先借助 Bott–Chern 定义。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十六章)
