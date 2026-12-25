# 第三十五章　周期格点的有根森林中，小质量参数使根越来越少，其速度为何依赖空间维数

上一章把有根生成森林的根数分布与 $\det(L+tI)$ 的 Laplace 本征值联系起来。现在令图为周期规则格点：当格点数很大后，每单位体积的根数期望如何由谱积分确定？随着根权（或质量参数）$t$ 趋零，低频 Laplace 谱密度会造成明显的维数区别。本章先取周期盒边长趋于无穷而 $t>0$ 固定，再研究得到的根密度及方差密度的小 $t$ 渐近。两个极限的次序明确分开，不宣称任意有限盒与小质量参数的联合尺度都具有相同规律。

## 35.1　周期格点谱和极限根密度

取 $d\ge1$、$N\ge3$，周期格点顶点集合 $(\mathbb Z/N\mathbb Z)^d$，相邻格点边权一，微分方向周期闭合。图 Laplace 的 Fourier 本征值为
$$
 \lambda(k)=2\sum_{\ell=1}^d(1-\cos(2\pi k_\ell/N)),
       \qquad k_\ell\in\{0,\ldots,N-1\}.
 \tag{35.1}
$$
记总体积（顶点数）为 $V_N=N^d$，取各顶点共同根权 $t>0$，根数 $R_{N,t}$。由 (34.5)，
$$
 \begin{aligned}
 \frac{\mathbb E R_{N,t}}{V_N}
  &=\frac1{N^d}\sum_k\frac{t}{t+\lambda(k)},\\
 \frac{\operatorname{Var}(R_{N,t})}{V_N}
  &=\frac1{N^d}\sum_k\frac{t\lambda(k)}{(t+\lambda(k))^2}.
 \end{aligned}
 \tag{35.2}
$$

**定理 35.1（固定质量下的密度极限）。** 定义
$$
 \Lambda(\theta)=2\sum_{\ell=1}^d(1-\cos\theta_\ell),
 \qquad \theta\in[-\pi,\pi]^d .
$$
每个固定 $t>0$，当 $N\to\infty$，
$$
 \frac{\mathbb E R_{N,t}}{V_N}\to\rho_d(t)
 =\frac1{(2\pi)^d}\int_{[-\pi,\pi]^d}\frac{t}{t+\Lambda(\theta)}\,d\theta,
 \tag{35.3}
$$
且
$$
 \frac{\operatorname{Var}(R_{N,t})}{V_N}\to\sigma_d^2(t)
 =\frac1{(2\pi)^d}\int_{[-\pi,\pi]^d}
                  \frac{t\Lambda(\theta)}{(t+\Lambda(\theta))^2}\,d\theta
 =t\rho_d'(t)>0 .
 \tag{35.4}
$$
根密度 $R_{N,t}/V_N$ 依概率（甚至均方）趋于 $\rho_d(t)$。

**证明。** 两个求和均是连续周期被积函数的 Riemann 和，因为 $t>0$ 时分母严格正。对 $\rho_d$ 求 $t$ 导数，在正 $t$ 的紧邻域内有统一积分控制，并由 $\partial_t[t/(t+\Lambda)]=\Lambda/(t+\Lambda)^2$ 得最后恒等式。被积函数除零点之外严格正，故方差密度正。有限体积方差由 (35.2) 至多 $V_N/4$（每项 Bernoulli 方差至多 $1/4$），除以体积平方趋零；结合均值极限即得均方结论。证毕。

注意根密度虽是各个根指标的平均，但证明浓缩时没有假设顶点根事件独立；它们具有上一章所述的行列式相关性。独立 Bernoulli 表示只适用于总根数的分布。

## 35.2　一维可以准确积分

**定理 35.2（一维根密度和方差密度的精确式）。** 对 $d=1$，
$$
 \rho_1(t)=\sqrt{\frac t{t+4}},\qquad
 \sigma_1^2(t)=\frac{2\sqrt t}{(t+4)^{3/2}} .
 \tag{35.5}
$$
因此 $t\downarrow0$ 时 $\rho_1(t)\sim\tfrac12\sqrt t$、$\sigma_1^2(t)\sim\tfrac14\sqrt t$。

**证明。** $\Lambda(\theta)=2(1-\cos\theta)=4\sin^2(\theta/2)$。由偶对称将 (35.3) 化为在 $[0,\pi]$ 的积分，再作 $u=\tan(\theta/2)$，$d\theta=2du/(1+u^2)$，$\sin^2(\theta/2)=u^2/(1+u^2)$，得
$$
 \rho_1(t)=\frac{2t}{\pi}\int_0^\infty
                             \frac{du}{t+(t+4)u^2}
          =\frac{2t}{\pi}\frac{\pi}{2\sqrt{t(t+4)}},
$$
即第一式。对它求导乘 $t$，由 (35.4) 得第二式。取小 $t$ 极限即得。证毕。

## 35.3　二维临界对数和高维线性律

在小角度时
$\Lambda(\theta)=|\theta|^2+O(|\theta|^4)$，且固定小邻域内存在正的常数上下界使 $\Lambda$ 与 $|\theta|^2$ 等价。唯一零点是 $\theta=0$（在所取基本域内）。因此低频区积分的可积性取决于角变量维数。

**定理 35.3（根密度的小质量维数律）。** 当 $t\downarrow0$，
$$
 \rho_2(t)=\frac{t}{4\pi}\log(1/t)+O(t),
 \tag{35.6}
$$
而当 $d\ge3$，
$$
 \rho_d(t)\sim t\, g_d,\qquad
 g_d=\frac1{(2\pi)^d}\int_{[-\pi,\pi]^d}
                              \frac{d\theta}{\Lambda(\theta)}
       \in(0,\infty).
 \tag{35.7}
$$

**证明。** 对二维，取固定足够小的球形邻域 $|\theta|<\epsilon$。其外 $\Lambda$ 有正下界，所以对 $\rho_2$ 的贡献为 $O(t)$。在球内，比对
$$
 \left|\frac{t}{t+\Lambda(\theta)}
               -\frac{t}{t+|\theta|^2}\right|
 \le\frac{Ct|\theta|^4}{(t+c|\theta|^2)(t+|\theta|^2)}
 \le C't .
$$
因此替换的积分误差为 $O(t)$。球内用二维极坐标，
$$
 \frac1{(2\pi)^2}\int_{|\theta|<\epsilon}\frac{t}{t+|\theta|^2}d\theta
 =\frac{t}{4\pi}[\log(t+\epsilon^2)-\log t],
$$
得到 (35.6)。当 $d\ge3$ 时，$\Lambda^{-1}$ 在零点邻域的积分与 $\int_0^\epsilon r^{d-3}dr$ 同阶、有限，外部亦有限；对 $\rho_d(t)/t$ 的积分，用 $\Lambda^{-1}$ 支配并逐点趋于它（可忽略零点），得 (35.7)。证毕。

方差密度与根密度还有一个直接差值公式：
$$
 \rho_d(t)-\sigma_d^2(t)=\frac1{(2\pi)^d}
             \int\frac{t^2}{(t+\Lambda(\theta))^2}d\theta\ge0 .
 \tag{35.8}
$$

**推论 35.4（二维与高维的方差密度）。** 对 $t\downarrow0$，
$$
 \sigma_2^2(t)\sim\frac{t}{4\pi}\log(1/t),\qquad
 \sigma_d^2(t)\sim t\,g_d\quad(d\ge3).
 \tag{35.9}
$$

**证明。** 对二维，(35.8) 在零附近的积分由常数乘 $\int_0^\epsilon t^2r/(t+cr^2)^2dr=O(t)$ 控制，外部积分为 $O(t^2)$，故与 (35.6) 相比低一阶。对 $d\ge3$，将 (35.8) 除以 $t$，被积函数 $t/(t+\Lambda)^2$ 在每个非零点趋零，且被 $\Lambda^{-1}$ 控制（$t/(t+\Lambda)^2\le1/(t+\Lambda)\le1/\Lambda$）。支配收敛给差为 $o(t)$，得到第二式。证毕。

所以在一维中根密度和方差密度的比值趋向 $2$（方差约为均值的一半），而二维及以上小质量时方差密度和均值密度具有相同领先项。这是总根数的低频谱统计结论，不表示森林在空间中成为完全独立的点过程。

## 35.4　固定质量下根数的中心极限

**定理 35.5（周期森林根数的正态涨落）。** 固定 $t>0,d\ge1$，当 $N\to\infty$，
$$
 \frac{R_{N,t}-\mathbb E R_{N,t}}{\sqrt{V_N}}
       \Longrightarrow N(0,\sigma_d^2(t)).
 \tag{35.10}
$$

**证明。** 上一章定理34.2 给根数分布等于 $V_N$ 个独立 Bernoulli 变量和。对每个 $N$ 使用这个独立变量阵列，将各变量先减去其期望。绝对值均至多一，总方差 $s_N^2=\operatorname{Var}(R_{N,t})$ 满足 $s_N^2/V_N\to\sigma_d^2(t)>0$，因此 $s_N\to\infty$。对以 $s_N$ 归一的独立中心变量阵列，任何固定正的 Lindeberg 阈值下，充分大 $N$ 时所有单项绝对值都小于该阈值，故 Lindeberg 条件成立。Lindeberg–Feller 中心极限定理给总和除以 $s_N$ 趋于标准正态；乘 $s_N/\sqrt{V_N}\to\sigma_d(t)$ 即得 (35.10)。证毕。

中心化采用有限盒中的准确均值。仅凭 (35.3) 的均值密度极限，还不能无条件把 $\mathbb E R_{N,t}$ 换成 $V_N\rho_d(t)$ 而保持 (35.10) 的同一中心；要这样替换须另外控制 Riemann 和误差在 $\sqrt{V_N}$ 尺度下趋零。

## 习题

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 对一维周期格点，直接求固定正质量下的 $\rho_1(t)$ 及 $t\downarrow0$ 的首项，核对 (35.5)。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 对任意 $d$ 证明 $t>0$ 时 $0<\rho_d(t)<1$、$0<\sigma_d^2(t)\le1/4$，并说明 $\rho_d(t)$ 随 $t$ 严格递增。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 在二维证明小球 $\{|\theta|<\epsilon\}$ 中，$t/(t+|\theta|^2)$ 的归一化积分等于 $\frac{t}{4\pi}\log[(t+\epsilon^2)/t]$，计算主项的对数系数。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 由 (35.5) 证明对于一维，$\lim_{t\downarrow0}\sigma_1^2(t)/\rho_1(t)=1/2$；对于 $d\ge2$ 由本章的其他结果求相同比值极限。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 对固定有限 $N$，令 $t\downarrow0$，证明 $\mathbb E R_{N,t}/V_N$ 趋于 $1/V_N$。解释该结论为何与大盒极限后的一维 $\rho_1(t)\sim\sqrt t/2$ 仅在各自的极限次序下相容。

</div>
