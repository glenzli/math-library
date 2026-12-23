# 第二十一章　在平直环面上，把每种频率分成两种方向

在环面上，绕一圈回来能读到一个周期，好像场里有一部分不是任何单值函数的外微分。另一方面，局部变化又可以用不同频率展开。两件事如何同时记账？非零频率各自能按平行和垂直于该频率的方向拆开。拿常数方向的 $dx$ 与 $d(\sin x)$ 对照：后者在一圈积分中首尾相消，前者留下 $2\pi$。我们将证明，针对闭形式，别的非零频率也都能收进恰当项；没有闭性时，不宜把任意一条闭路的积分直接归给零频。

## 21.1　非零频率提供一个可以除掉的数

取 $\mathbb T^n=\mathbb R^n/(2\pi\mathbb Z)^n$，用标准平直度量和定向。形式的系数可展开为
$$
\omega(x)=\sum_{m\in\mathbb Z^n}\widehat\omega(m)e^{im\cdot x},
$$
其中 $\widehat\omega(m)$ 是常系数复 $k$ 阶形式；若 $\omega$ 为实，这些系数满足共轭对称。下文用归一化的 Haar 测度作 $L^2$ 内积，实际积分周期时仍用几何意义的积分。光滑系数反复分部积分产生任意阶多项式衰减，因此级数逐项微分合法。

置 $m^\flat=\sum_jm_j\,dx^j$，$\varepsilon_m$ 表示楔乘 $m^\flat$，$\iota_m$ 表示缩并同一个向量。由[上一章](20_hodge_star_codifferential_and_harmonic_forms.md)的公式，
$$
d\ \longleftrightarrow\ i\varepsilon_m,\qquad
\delta\ \longleftrightarrow\ -i\iota_m,\qquad
\Delta\ \longleftrightarrow\ |m|^2 I,\qquad
\varepsilon_m\iota_m+\iota_m\varepsilon_m=|m|^2 I.
\tag{21.1}
$$
非零频率能除以 $|m|^2$，但不能在 $m=0$ 时这样做。定义 $h=\widehat\omega(0)$，并定义减去零模后的逆算子 $G$：
$$
\widehat{G\omega}(m)=
\begin{cases}
|m|^{-2}\widehat\omega(m),&m\ne0,\\
0,&m=0.
\end{cases}
\tag{21.2}
$$
于是 $G\omega$ 仍光滑，且 $G$ 与 $d,\delta$ 交换。这个逆不是对任意右端都求解 $\Delta$，因为 $\Delta$ 总把零模消掉。

## 21.2　明确计算正交 Hodge 分解

**定理 21.1（平直环面的 Hodge 分解）。** 每个光滑 $k$ 阶形式有分解
$$
\omega=h+d\delta G\omega+\delta dG\omega .
\tag{21.3}
$$
三项在 $L^2$ 下两两正交，分别是调和项、恰当项、余恰当项（属于 $\delta$ 的像）。在这三类之中分解的三项唯一。在非零模 $m$，后两项分别是原系数经以下正交投影的结果：
$$
P_d(m)=\frac{\varepsilon_m\iota_m}{|m|^2},\qquad
P_\delta(m)=\frac{\iota_m\varepsilon_m}{|m|^2}.
\tag{21.4}
$$

**证明。** 按 (21.1) 和 (21.2)，$\Delta G\omega=\omega-h$；展开 $\Delta$ 即得 (21.3)，并逐模给 (21.4)。同一频率中 $\varepsilon_m$ 的伴随是 $\iota_m$，故两块投影都是自伴的；二者和为恒等，且乘积为零（$\varepsilon_m^2=\iota_m^2=0$），所以各自幂等且正交。不同频率由 Parseval 正交，零频中的 $h$ 与后两项也正交。反过来，任意恰当形式的各非零模都在 $\varepsilon_m$ 的像，(21.1) 给其在 $P_d$ 下不变；任意余恰当形式同理在 $P_\delta$ 下不变。调和形式非零频系数都因 $|m|^2\ne0$ 消失，所以正好是常系数形式。由这些固定投影可从总和中逐项恢复三者，故分解项唯一；这里不声称任选的原始势函数也唯一。

**例 21.2（迹线方向上的两种分量）。** 在二维给 $\omega=\cos x\,dx-\cos x\,dy+2\,dy$。其中 $2\,dy$ 是零模；$\cos x\,dx=d(\sin x)$，而 $-\cos x\,dy=\delta(\sin x\,dx\wedge dy)$。两个非零部分都只用频率 $(\pm1,0)$，在这个频率上恰当的一阶分量平行于 $dx$，余恰当的一阶分量平行于 $dy$。这也是 (21.4) 在一阶形式上最直接的图景。

## 21.3　由周期和能量分辨何时没有剩项

**推论 21.3（闭形式的周期判据与能量界）。** 若 $d\omega=0$，则 $\omega$ 与 $h$ 表示同一个 de Rham 类。更具体地，写
$$
h=\sum_{|I|=k}c_I\,dx^{i_1}\wedge\cdots\wedge dx^{i_k}.
$$
对每个递增指标 $I$，把其他坐标固定在零，按 $I$ 的自然顺序定向所得坐标子环面 $\mathbb T^I$，有 $\int_{\mathbb T^I}\omega=(2\pi)^k c_I$。因此闭形式恰当当且仅当这些周期全部为零，$H_{\rm dR}^k(\mathbb T^n)$ 的维数为 $\binom nk$。此外，对任意光滑形式，
$$
\|\omega-h\|_{L^2}^2\le \|d\omega\|_{L^2}^2+\|\delta\omega\|_{L^2}^2.
\tag{21.5}
$$

**证明。** $d\omega=0$ 时，由 $G$ 与 $d$ 交换有 $dG\omega=0$，故 (21.3) 只剩零模与恰当项。恰当项在闭子环面上积分为零（限制与 $d$ 交换，再用 Stokes）；对 $h$，只留下 $I$ 对应的坐标楔积，其积分为 $(2\pi)^k$，得到所有周期。零阶时子环面是一个点，积分按取值理解。所有常系数形式都闭，且恰当形式的平均系数为零，故这些类给出一组基。最后，由 (20.4)、(21.1) 与 Parseval，
$$
\|d\omega\|^2+\|\delta\omega\|^2
=\sum_{m\ne0}|m|^2\|\widehat\omega(m)\|^2
\ge\sum_{m\ne0}\|\widehat\omega(m)\|^2=\|\omega-h\|^2.
$$
这里用非零整数频率 $|m|\ge1$。环面上的显式逆与周期判据依赖平直 Fourier 结构；一般紧 Riemann 流形的调和代表存在性还需要进一步的椭圆理论。

## 习题

<div data-mb-exercise="ch21-ex01">

**习题 21.1。** 在 $\mathbb T^2$ 的频率 $m=(1,2)$，求 $dx$ 在 (21.4) 下的两个投影。写出 $e^{i(x+2y)}dx$ 的一个恰当势，使它的外微分正好给出恰当分量。

</div>

<div data-mb-exercise="ch21-ex02">

**习题 21.2。** 在 $\mathbb T^3$ 上取 $\omega=d(\cos(x+y))+dy+2\,dz$。计算它的调和项和三个坐标圆周上的周期，判断它是否恰当。

</div>

<div data-mb-exercise="ch21-ex03">

**习题 21.3。** 证明 (21.5) 中的常数一不能减小，并给出该不等式取等的完整频率条件。

</div>

<div data-mb-exercise="ch21-ex04">

**习题 21.4。** 把环面度量改为 $g=\sum_j a_j^2(dx^j)^2$，其中 $a_j>0$ 固定。求 Hodge Laplacian 在频率 $m$ 上的乘子，继而求 (21.5) 中右侧在这个度量下的最佳乘数。

</div>

<div data-mb-exercise="ch21-ex05">

**习题 21.5。** 若 $\omega$ 是 $k\ge1$ 阶闭形式且零均值，证明 $\beta=\delta G\omega$ 是一个零均值且 $\delta\beta=0$ 的原始势，满足 $d\beta=\omega$。若另一个势也满足这两个附加条件，证明两者相同。

</div>

[本章习题解答](SOLUTIONS.md#第二十一章)
