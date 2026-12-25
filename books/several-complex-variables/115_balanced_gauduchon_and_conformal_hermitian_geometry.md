# 第一百一十五章　平衡、Gauduchon 与共形 Hermitian 几何

Hopf 流形给出了一个紧复流形无法具有 Kähler 形式的明确例子。然而在非 Kähler 几何中，还可以寻求比度量本身闭更弱的条件：例如要求度量的 $n-1$ 次外积闭，或者只要求这个外积的 $\partial\bar\partial$ 导数消失。这些条件仍足以保留某些重要的积分分部性质。下面区分几种常见的 Hermitian 结构，用一个简单的全局积分恒等式证明 Gauduchon 度量的共形唯一性，并回到 Hopf 模型验证这些条件确实有所不同。

## 115.1　几种闭性条件并不等价

设 $X$ 是复 $n$ 维流形，$n\ge2$；Hermitian 形式 $\omega$ 指光滑严格正实 $(1,1)$ 形式，不要求闭性。定义：

- Kähler 条件：$d\omega=0$。
- 平衡（balanced）条件：$d(\omega^{n-1})=0$。
- Gauduchon 条件：$\partial\bar\partial(\omega^{n-1})=0$。

由 Leibniz 法则，第一条件蕴含第二条件。第二条件又使 $\omega^{n-1}$ 同时 $\partial$、$\bar\partial$ 闭（两项类型不同，不能互相抵消），故蕴含第三条件。当 $n=2$ 时，第二条件实际上就是第一条件；当 $n>2$，平衡条件只消去 $d\omega$ 与 $\omega^{n-2}$ 的外积，不要求 $d\omega$ 本身为零。

另一常见条件为局部共形 Kähler（locally conformally Kähler）：存在闭实一形式 $\vartheta$ 使 $d\omega=\vartheta\wedge\omega$。该形式称 Lee 一形式，因为 $\vartheta$ 局部恰当，可局部写为 $df$，从而 $e^{-f}\omega$ 是 Kähler 形式；若全局 $\vartheta=df$，则为全局共形 Kähler。第一百一十四章的 Hopf 形式就是局部但非全局共形 Kähler 的例子。

对于 $n\ge2$，若同一 Hermitian 形式既为平衡又为局部共形 Kähler，则它本身 Kähler。事实上
$$
                       0=d(\omega^{n-1})
                           =(n-1)\vartheta\wedge\omega^{n-1}.
$$
在每个切空间上，一形式到 $(2n-1)$ 次形式的线性映射 $\alpha\mapsto\alpha\wedge\omega^{n-1}$ 是单射：因 $\omega$ 非退化，存在唯一向量 $v$ 满足 $\iota_v\omega=\alpha$，于是 $\iota_v(\omega^n)=n\alpha\wedge\omega^{n-1}$。当此式为零时，非零体积形式 $\omega^n$ 的内乘迫使 $v=0$，故 $\alpha=0$。应用于 Lee 一形式得 $\vartheta=0$，因此 $d\omega=0$。

## 115.2　Gauduchon 条件下的积分分部

设 $X$ 紧连通无边界，$\omega$ 为 Gauduchon 形式，记 $T=\omega^{n-1}$。与前面的 Kähler 积分分部不同，此处不一定有 $dT=0$，但已知 $\mathcal DT=0$。通过分布导数的双重积分分部（即 (98.1) 的同号公式），对任意光滑实函数 $h$，
$$
                         \int_X\mathcal D h\wedge T
                             =\int_X h\,\mathcal DT=0 .
\tag{115.1}
$$
若取 $h=f^2$，再用乘法法则 $\mathcal D(f^2)=2f\mathcal Df+(i/\pi)\partial f\wedge\bar\partial f$，得到
$$
                \int_X f\mathcal Df\wedge T
                       =-\frac{i}{2\pi}\int_X\partial f\wedge\bar\partial f
                                                          \wedge T .
\tag{115.2}
$$
右侧为非正，且只有 $df=0$ 时才为零，因为 $T=\omega^{n-1}$ 严格正于这一配对。虽然 $dT$ 可能不为零，针对这种特殊的同函数二次式，仍有和 Kähler 情形相同的能量积分符号。这里不能任意把含非闭 $T$ 的每一种一阶积分分部都当作闭形式情况处理。

## 115.3　Gauduchon 代表的共形唯一性

**定理 115.1。** 设 $\omega$ 为紧连通复流形（$n\ge2$）上的 Gauduchon 形式，$\tilde\omega=e^h\omega$ 与之共形（$h$ 为光滑实函数）。若 $\tilde\omega$ 也为 Gauduchon，则 $h$ 为常数。

**证明。** 记 $f=e^{(n-1)h}>0$，$T=\omega^{n-1}$。两个 Gauduchon 条件恰为 $\mathcal DT=0$ 和 $\mathcal D(fT)=0$。将后一式乘 $f$ 并积分，通过完整的双重积分分部而不是假定 $T$ 闭，可得
$$
                 0=\int_X f\mathcal D(fT)
                                =\int_X f T\wedge\mathcal Df .
$$
积分分部等式适用于光滑紧无边界情形；将 $fT$ 视作一个测试形式即可核对符号。由 (115.2)，这迫使 $\int_X i\partial f\wedge\bar\partial f\wedge T=0$。严格正性与非负密度意味着 $df=0$，连通性给 $f$ 常数。因 $n-1>0$，$h$ 也常数。证毕。

所以同一共形类中的 Gauduchon 代表一旦存在，唯一到正常数倍；指定总体积 $\int_X\omega^n$ 后便恰有至多一个。这与 Kähler 类中的势唯一性是不同的几何问题。经典 Gauduchon 存在性定理（本章不证明）还断言：在紧连通复流形上，任意 Hermitian 度量的共形类都有这样的 Gauduchon 代表。本节只用直接积分恒等式证明其唯一性。

## 115.4　Hopf 模型满足 Gauduchon，却没有平衡度量

在第一百一十四章的 Hopf 流形覆盖空间，$\omega_H=t^{-1}\beta$，$t=\|z\|^2$，$\beta=\mathcal Dt$。则
$$
             \mathcal D(\omega_H^{\,n-1})
                          =\mathcal D(t^{-(n-1)})\wedge\beta^{n-1}=0 .
\tag{115.3}
$$
确实，第九十八章迹公式说明左侧只与 $t^{-(n-1)}$ 的实 Laplace 成比例；径向计算
$$
    n f'(t)+t f''(t)=
             n(1-n)t^{-n}+t\,n(n-1)t^{-n-1}=0,
                     \qquad f(t)=t^{-(n-1)}
$$
给出其在穿孔空间上的消失。因 $\omega_H$ 可降到商流形，这证明它确实是 Gauduchon 代表。

而 Hopf 流形不仅这个度量不平衡，实际上不存在任何平衡 Hermitian 形式。设 $\alpha=\mathcal D\log t$，它是半正定 $(1,1)$ 形式，秩为 $n-1>0$，并且在伸缩下不变，故能降到商流形。又 $d^c\log t$ 本身在伸缩下不变，因而亦能降到商空间，给 $\alpha=(4\pi)^{-1}d(d^c\log t)$ 为全局精确形式。若 $\omega_b$ 平衡，$d(\omega_b^{n-1})=0$ 则
$$
                             \int_{X_q}\alpha\wedge\omega_b^{n-1}=0
$$
由 Stokes 成立。但在 $X_q$ 每一点，$\alpha$ 半正定且非零，$\omega_b$ 严格正，故它们的该顶次外积严格正，使积分大于零，矛盾。这也说明 (115.3) 的 Gauduchon 性确实比平衡条件弱，而不是对一个适当常数缩放后的 Kähler 条件的重写。

## 习题

<div data-mb-exercise="ch115-ex01">

**练习 115.1。** 在任意复维 $n\ge2$ 中，证明 Kähler 形式为平衡形式，平衡形式为 Gauduchon 形式。为什么复维二时平衡条件无法比 Kähler 条件更弱？

</div>

<div data-mb-exercise="ch115-ex02">

**练习 115.2。** 设 $\omega$ 是紧连通 Kähler 流形（$n\ge2$）的 Kähler 形式，$e^h\omega$ 仍为平衡形式。证明 $h$ 为常数。

</div>

<div data-mb-exercise="ch115-ex03">

**练习 115.3。** 设 $\omega$ 为 Gauduchon 形式，证明 $\int_X \mathcal D f\wedge\omega^{n-1}=0$。若 $\mathcal D f$ 半正定，证明全局实函数 $f$ 必为常数（可额外用紧复流形的最大模原理）。

</div>

<div data-mb-exercise="ch115-ex04">

**练习 115.4。** 若两个 Gauduchon 代表属于同一共形类且总量 $\int_X\omega^n$ 相等，利用定理 115.1 证明二者相等。

</div>

<div data-mb-exercise="ch115-ex05">

**练习 115.5。** 对 Hopf 流形的 $\omega_H$，利用 Lee 一形式周期或 (115.1)–(115.3) 说明其既为 Gauduchon 又为局部共形 Kähler，但不可能为平衡形式；要给出与 $n\ge2$ 相符的具体论证。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十五章)
