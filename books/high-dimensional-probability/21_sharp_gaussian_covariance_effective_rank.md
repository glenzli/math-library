# 第二十一章　高斯样本协方差的有效秩，哪两项都不能省

样本方差的误差有两种来源。样本多的时候，许多小方向会同时和最大方差方向发生微弱的串扰，合在一起是平方根量级。样本很少而总能量很大时，单条异常并不必发生：一条正常高斯样本就已经带了许多能量，而它的二阶矩全挤在一个方向上。本章分别证明这两种误差的下界，再同[上一章](20_gaussian_ellipsoid_uniform_stretch.md)的上界合起来。结论只用最大特征值和总能量，放到真正的无限维空间也成立。

## 21.1 有效秩给出两段误差

设 $X_1,\ldots,X_n$ 是实可分 Hilbert 空间 $H$ 中的独立同分布中心高斯随机元，协方差算子 $\Sigma$ 为非零正迹类，记
$$
 L=\|\Sigma\|_{\rm op},\qquad r=\frac{\operatorname{tr}\Sigma}{L},
 \qquad \widehat\Sigma=\frac1n\sum_{i=1}^n X_i\otimes X_i,\qquad x=r/n.
 \tag{21.1}
$$
$x$ 是无量纲的负荷；比较所需样本数时，比较的是 $r$ 而不是坐标总数。$\Sigma=0$ 时在中心模型下 $X_i=0$ 几乎必然，误差恒为零。

**定理 21.1（高概率上界与两侧期望阶）。** 写 $H_n=\|\widehat\Sigma-\Sigma\|_{\rm op}$。对 $t>0$，令 $v=(\sqrt r+t+3/2)/\sqrt n$，则
$$
 \Pr\{H_n>L(2v+v^2)\}\le 2e^{-t^2/2}.
 \tag{21.2}
$$
进一步，
$$
 \frac1{12}L(\sqrt x+x)\le E H_n\le21L(\sqrt x+x).
 \tag{21.3}
$$
存在与 $\Sigma,n$ 无关的常数 $c_0>0$，使 $H_n\ge L(\sqrt x+x)/24$ 的概率至少 $c_0$。因此对任意逐次改变协方差的中心高斯模型，$H_n/L\to0$ 依概率成立当且仅当 $r/n\to0$。

**证明。** 先在有限维证明。将样本写成 $A$ 乘标准高斯向量，定理 20.1 与平方差式直接给（21.2）。为积分尾界，记 $V=M^{-1}\sup_{\|u\|=1}|\|GAu\|-\sqrt n\|Au\||$，其中 $M=\sqrt L$。令 $J=(V-\sqrt r-3/2)_+$，则 $\Pr(J>t)\le2e^{-t^2/2}$，故
$$
 EJ\le\sqrt{2\pi}<3,\qquad E J^2\le4,\qquad E J^4\le16 .
$$
因 $r\ge1$，有 $V\le(5/2)\sqrt r+J$，于是 $EV\le(11/2)\sqrt r$、$EV^2\le21r$、$EV^4\le441r^2$。这些分别来自直接相加、$(a+b)^2\le2(a^2+b^2)$ 与 $(a+b)^4\le8(a^4+b^4)$。又 $H_n/L\le2V/\sqrt n+V^2/n$。取期望得（21.3）的上界，取平方得
$$
 E H_n^2\le L^2(168x+882x^2)\le882L^2(\sqrt x+x)^2 .
 \tag{21.4}
$$

下面证两个不同的下界。取最大特征值的一个单位特征向量 $e$，将样本拆为 $X_i=\sqrt L\,Z_i e+Y_i$。独立标准实正态 $Z_i$ 与 $Y_i\in e^\perp$ 整组独立，$Y_i$ 的协方差为 $\Sigma_\perp$，其迹为 $L(r-1)$。$(\widehat\Sigma-\Sigma)e$ 沿 $e$ 的分量是 $L(Q/n-1)$，其中 $Q=\sum_iZ_i^2$。对任意有有限四阶矩的实变量 $S$，Hölder 给 $E|S|\ge (ES^2)^{3/2}/(ES^4)^{1/2}$（非零时）；对 $S=Q-n$，$\operatorname{Var}Q=2n$，$E(Q-n)^4=12n^2+48n$，由独立的 $Z_i^2-1$ 展开可得。因此 $E|Q-n|\ge\sqrt n/3$，给 $E H_n\ge L/(3\sqrt n)$。

垂直分量是 $\sqrt L\,n^{-1}\sum_i Z_iY_i$。给定 $Z=(Z_1,\ldots,Z_n)$，其分布与 $\sqrt L\,\|Z\|Y/n$ 一样，$Y$ 是独立的同协方差高斯向量。中心高斯向量 $B$ 的平方范数有四阶界 $E\|B\|^4\le3(E\|B\|^2)^2$：在特征基上展开得到 $(\operatorname{tr}\Sigma_B)^2+2\operatorname{tr}(\Sigma_B^2)$。再用刚才的 Hölder 界，有 $E\|Z\|\ge\sqrt{n/3}$ 及 $E\|Y\|\ge\sqrt{L(r-1)/3}$（零向量情形也成立）。于是 $E H_n\ge (L/3)\sqrt{(r-1)/n}$。两个方向择大给 $E H_n\ge L\sqrt{x}/(3\sqrt2)$。

最后以任一非零样本的方向作测试，可见 $H_n\ge \|X_1\|^2/n-L$；若样本为零，同一界平凡成立。取期望给 $E H_n\ge L(x-1)$，在 $x\ge2$ 时至少 $Lx/2$。在 $x\le2$ 时平方根下界已给不小于 $L(\sqrt x+x)/12$；在 $x\ge2$ 时后一项也足够。结合（21.4），Cauchy–Schwarz 给非负随机量的半均值下界 $\Pr\{H_n\ge EH_n/2\}\ge(EH_n)^2/(4EH_n^2)$，所以可以选统一的 $c_0=(4\cdot12^2\cdot882)^{-1}$。

将这些结论延伸到 $H$ 时，可取增大的有限维投影 $P_m$，使其都包括 $e$ 并强收敛到恒等。压缩协方差的算子范数始终是 $L$，迹递增到 $\operatorname{tr}\Sigma$；压缩误差的算子范数由自伴算子的二次型刻画递增到 $H_n$，同第十九章。对（21.2）的严格超出事件用递增并且压缩的 $r_m\le r$，对期望和二阶矩用单调收敛，即给出全空间的相同结论，无需假设存在取值于 $H$、协方差为恒等的标准高斯向量。最后 $r/n\to0$ 时由期望上界与 Markov 得相对误差依概率趋零；若 $r/n$ 沿子列有正下界，统一正概率下界排除这一点。

两种量级都可以在同一个高斯模型族里看见：$r\ll n$ 才以 $\sqrt{r/n}$ 为首；$r\gg n$ 则以线性项为首，经验二阶矩把许多方向的能量集中在样本张成的有限子空间。这一类有效秩界在 [Koltchinskii 与 Lounici 的原始论文](https://arxiv.org/abs/1405.2468) 中有更一般的 Banach 空间形式和进一步的浓缩结论；这里用椭球比较给出直接的 Hilbert 空间证明。

## 21.2 估计均值只少一份独立高斯样本

**定理 21.2（样本均值去中心）。** 若 $X_i$ 同为均值 $\mu$、协方差 $\Sigma$ 的独立高斯样本，$n\ge2$，则
$$
 S=\frac1{n-1}\sum_{i=1}^n(X_i-\overline X)\otimes(X_i-\overline X)
$$
独立于 $\overline X$，而且与用 $n-1$ 个中心高斯样本按（21.1）构造的算子同分布。因此（21.2）及（21.3）只须将 $n$ 换成 $n-1$。

**证明。** 对时间指标 $i$ 作正交变换，第一行为 $(1,\ldots,1)/\sqrt n$。若将 $X_i-\mu$ 变换成 $Z_1,\ldots,Z_n$，则任意有限组标量投影仍联合高斯，跨行协方差为零，同一行的协方差是 $\Sigma$；所以各 $Z_i$ 相互独立，且同为中心高斯（在 $H$ 中可由可数坐标核实）。$Z_1=\sqrt n(\overline X-\mu)$，而去中心是删掉这个坐标：由正交性，$\sum_i(X_i-\overline X)\otimes(X_i-\overline X)=\sum_{i=2}^n Z_i\otimes Z_i$。得所求。若分母仍用 $n$，那是 $(n-1)S/n$，不是同一个无偏量；$n=1$ 的去中心矩只能为零，也没有上述 $S$。

## 习题

[查看本章题解](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 设无限维协方差的特征值为 $\lambda_j=j^{-2}$。写出期望误差阶，并证明任意 $n$ 条观测的经验二阶矩误差至少为 $(n+1)^{-2}$。为何这个确定下界不是高斯模型下的正确平均阶？

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 取 $\Sigma=\operatorname{diag}(4,1,1)$、$n=1$。不直接求随机矩阵的最大特征值，精确算出 $(\widehat\Sigma-\Sigma)e_1$ 的垂直分量长度的期望，给出算子范数误差的一个下界。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 一维未知均值高斯样本，$n=3$、方差为 $\lambda>0$。写出无偏样本方差的分布与均值、方差，再对分母取 $n$ 的估计重复计算。说明两种估计各自是否独立于样本均值。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 令总体协方差为 $I_{d_n}$。分别在 $d_n=\lfloor\sqrt n\rfloor$ 与 $d_n=2n$ 情况下比较误差期望阶、依概率一致性及样本二阶矩最小特征值的结论。不能由某次样本的秩不足直接推断所有谱误差尺度。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 给定 $0<\varepsilon\le1$、$0<\alpha<1$，用（21.2）求一个确保 $H_n\le \varepsilon L$ 的充分样本数，成功概率至少 $1-\alpha$。给一个便于估算数值的量级，再说明若总体均值未知应怎样调整此数。

</div>
