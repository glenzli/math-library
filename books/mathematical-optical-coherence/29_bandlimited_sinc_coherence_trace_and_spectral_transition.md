# 第二十九章　有限区间上的带限相干核，究竟拥有多少接近完整的模态

第九章把连续相干性描述为正积分算子的谱。现在考虑一个最简单的平坦频谱：它在一段频率带上取同一个值，带外取零。限制到有限空间区间以后，谱不再只有零和一，但是仍然有许多接近一的特征值。我们先不求每个模态的形状，而通过迹及平方迹研究有效模态数与谱过渡的宽度。

## 29.1 频率投影和区间限制的合成

设 $T,W>0$，区间 $I=[-T,T]$。以单位化 Fourier 变换
$\widehat f(\xi)=(2\pi)^{-1/2}\int_{\mathbb R}\exp(-i\xi x)f(x)\,dx$ 为约定。把 $f\in L^2(I)$ 作零延拓 $E_I f$，再取 Fourier 变换并限制在 $[-W,W]$，定义

$$
 (Af)(\xi)=\widehat{E_I f}(\xi)\quad(|\xi|\le W).
$$

它是从 $L^2(I)$ 到 $L^2([-W,W])$ 的 Hilbert–Schmidt 算子。定义 $K=A^*A$，则

$$
 (Kf)(x)=\int_I k_W(x-y)f(y)\,dy,\qquad
 k_W(s)=\frac1{2\pi}\int_{-W}^W\exp(i\xi s)d\xi
       =\frac{\sin(Ws)}{\pi s},\quad k_W(0)=\frac W\pi.
 \tag{29.1}
$$

当零延拓后作带限正交投影、再限制回 $I$，得到的是同一个 $K$。这里把平坦谱的强度选为一；整体强度若需归一化为一，可以将 $K$ 除以其迹。

**定理 29.1（特征值的范围与迹）。** $K$ 是自伴、正、迹类算子，非零特征值计重数记为 $\lambda_j$，满足 $0<\lambda_j<1$。事实上 $K$ 的零空间也平凡。其总和为

$$
 S:=\operatorname{tr} K=\sum_j\lambda_j=\frac{2TW}{\pi}.
 \tag{29.2}
$$

**证明。** 由 $K=A^*A$ 显然正且自伴，并为迹类，迹等于 $A$ 的 Hilbert–Schmidt 范数平方；其积分核绝对值恒为 $(2\pi)^{-1/2}$，故平方积分为 $4TW/(2\pi)$。由 Plancherel 定理，$\|Af\|^2\le\|f\|^2$，所以特征值不超过一。

若 $Kf=0$，则 $Af=0$。因为 $E_I f$ 有紧支撑且可积，其 Fourier 积分可以延拓为整函数（在紧复集上作一致支配或对幂级数逐项积分）；在一段实区间几乎处处为零即连续地处处为零，再由解析唯一性恒为零。Plancherel 给 $f=0$。若 $Kf=f$，则 $\|Af\|^2=\|f\|^2$，即 $\widehat{E_I f}$ 在带外几乎处处为零。由同样的整函数唯一性再次得到 $f=0$。故零和一都不是真正的特征值。$K$ 紧且正，自伴谱定理给正特征值的正交本征模态，非零谱只可能在零处累积。证毕。

这不是将有限区间上的带限函数称为有限维。$K$ 在无限维空间上单射而紧，故谱有无限多个正值；$S$ 衡量它们的总权重，不是秩。

## 29.2 非整数模态数的平方迹亏损

真正投影的特征值只有零和一，故 $\operatorname{tr}(K-K^2)=0$。对我们的限制算子，记

$$
 D=\operatorname{tr}(K-K^2)=\sum_j\lambda_j(1-\lambda_j).
$$

这个量直接记录与真正投影谱的偏差。利用 $\int_\mathbb R |k_W(s)|^2ds=W/\pi$（由 (29.1) 与 Plancherel），有

$$
 \begin{aligned}
 D&=\int_I\int_{\mathbb R\setminus I}|k_W(x-y)|^2dy\,dx\\
 &=\frac2{\pi^2}\int_0^\infty\min(s,2T)
                   \frac{\sin^2(Ws)}{s^2}\,ds.
 \end{aligned}
 \tag{29.3}
$$

第一式中，$\operatorname{tr}K^2=\|K\|_{\rm HS}^2=\int_{I\times I}|k_W(x-y)|^2dx\,dy$，而全直线内积分为 $W/\pi$，再乘区间长度给 $S$。第二式按差值 $s=x-y$ 换元：对于每个 $s$，符合条件 $x\in I,x-s\notin I$ 的 $x$ 的长度为 $\min(|s|,2T)$，核的平方偶对称，故得公式。

**定理 29.2（谱过渡的对数迹亏损）。** 当 $TW\to\infty$ 时，

$$
 D=\frac1{\pi^2}\log(2TW)+O(1).
 \tag{29.4}
$$

这里的有界误差可取为绝对常数。

**证明。** 记 $a=2TW$。用 $u=Ws$ 作换元，(29.3) 化成

$$
 D=\frac2{\pi^2}
 \left(\int_0^a\frac{\sin^2 u}{u}du
             +a\int_a^\infty\frac{\sin^2 u}{u^2}du\right).
 \tag{29.5}
$$

第二项在括号内介于零和一之间。对 $a\ge1$，第一项的 $[0,1]$ 积分有限；在 $[1,a]$ 上用 $\sin^2u=(1-\cos2u)/2$，得到 $\frac12\log a-\frac12\int_1^a\cos(2u)du/u$。后一个积分用 $\cos2u=(\sin2u)'/2$ 分部积分，边界项有界且余积分由常数倍的 $\int_1^\infty u^{-2}du$ 控制。故第一项为 $\frac12\log a+O(1)$。代回即得。证毕。

注意 $S$ 本身按 $TW$ 线性增加，$D$ 仅按其对数增加，二者的比例趋零。这使我们能说清有多少特征值真的接近一。

## 29.3 迹如何控制模态数

**命题 29.3（给定阈值下的计数）。** 对任意固定 $0<\alpha<1$，令 $N_\alpha=\#\{j:\lambda_j\ge\alpha\}$。则

$$
 |N_\alpha-S|\le\frac{D}{\min(\alpha,1-\alpha)}.
 \tag{29.6}
$$

对任意 $0<\varepsilon<1/2$，落在 $[\varepsilon,1-\varepsilon]$ 中的特征值个数至多 $D/(\varepsilon(1-\varepsilon))$。

**证明。** $N_\alpha<\infty$ 因 $\sum_j\lambda_j=S<\infty$。把差值写为 $\sum_{\lambda_j\ge\alpha}(1-\lambda_j)-\sum_{\lambda_j<\alpha}\lambda_j$。第一类的每项不超过 $\lambda_j(1-\lambda_j)/\alpha$，第二类不超过 $\lambda_j(1-\lambda_j)/(1-\alpha)$；取两部分之和并用更大的系数给 (29.6)。第二断言因为区间中的每项对 $D$ 的贡献至少 $\varepsilon(1-\varepsilon)$。证毕。

所以任意固定阈值的计数为 $2TW/\pi+O_\alpha(\log(2TW))$（$TW$ 大），过渡区也只有对数数量级的模态上界。这一结论只有计数意义，不是说某个特征值的精确位置已知，也没有推导过渡区的精细极限分布。

**例题 29.4（归一化的有效秩）。** 定义迹一的相干算子 $\widetilde K=K/S$，其谱为 $p_j=\lambda_j/S$。平方纯度记 $Q=\sum p_j^2=(S-D)/S^2$；有效秩定义为 $R_{\rm eff}=Q^{-1}$。当 $TW\to\infty$ 时，

$$
 R_{\rm eff}=\frac{S^2}{S-D}
 = S+D+O(D^2/S)
 = S+\frac1{\pi^2}\log(2TW)+O(1).
$$

因为 $S-D=\sum\lambda_j^2>0$，这个定义在任意 $T,W>0$ 都有意义。有效秩并不是将特征值截断为零后的真正秩。

这类带限与区间限制的共同本征模态由 [Slepian 与 Pollak, 1961](https://doi.org/10.1002/j.1538-7305.1961.tb03976.x) 研究。下一章直接证明一个与积分算子交换的微分算子。

## 习题

<div data-mb-exercise="ch29-ex01">

**练习 29.1。** 将区间 $I$ 改为 $[a-T,a+T]$，其中 $a\in\mathbb R$。证明谱与迹都不改变；若将带宽 $W$ 改为 $bW$、区间半长 $T$ 改为 $T/b$（$b>0$），同样证明谱不变。

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2。** 证明 $D>0$ 且 $D<S$。若 $0<TW\ll1$，利用 $|k_W(s)|\le W/\pi$ 证明 $\sum_j\lambda_j^2\le S^2$，并说明这意味着 $D/S\to1$，不是投影谱情形。

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3。** 当 $a=2TW\downarrow0$ 时，由 (29.1) 直接证明 $\operatorname{tr}K^2\sim S^2$，进而 $R_{\rm eff}\to1$。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4。** 对 $0<\alpha<1$，证明
$\sum_{\lambda_j<\alpha}\lambda_j\le D/(1-\alpha)$。若将 $\widetilde K$ 保留所有 $\lambda_j\ge\alpha$ 的模态，丢掉的归一化迹占比有何上界？阈值固定且 $TW\to\infty$ 时会怎样？

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5。** 令 $S,D$ 如本章，证明最大特征值 $\lambda_{\max}\ge1-D/S$。结合定理 29.1 说明大 $TW$ 时 $\lambda_{\max}$ 的极限。

</div>
