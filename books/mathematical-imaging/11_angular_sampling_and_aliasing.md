# 第十一章　只拍有限个角度时，角向细节怎样混在一起

这里不再缺整段角度，而是在半周里均匀地挑出若干个角度。每个方向仍有完整的一维投影。这些读数不会自动变成完整的二维频谱，因为相隔一定阶数的角向波纹，在所选方向上可能一模一样。本章算出哪些阶数会合并，并给出在角向平滑条件下的重建误差。探测器的距离变量仍可连续变化，所以这一步专门衡量方向取样的代价；距离频率的截断和噪声另算。

## 11.1 从半周投影得到整周频率样本

令 $f\in\mathcal S(\mathbb R^2)$。在每个频率圆 $\rho>0$ 上写傅里叶级数
$$
\widehat f(\rho n_\theta)=\sum_{k\in\mathbb Z}a_k(\rho)e^{ik\theta},
\qquad
a_k(\rho)=\frac1{2\pi}\int_0^{2\pi}
   \widehat f(\rho n_\theta)e^{-ik\theta}\,d\theta . \tag{11.1}
$$
平面 Schwartz 条件使每个圆上的级数绝对收敛，例如对 $\theta$ 积分分部两次即可。设测量 $N\ge1$ 个角度 $\theta_j=\pi j/N$，$0\le j<N$。正频率 $\sigma=\rho$ 给 $\widehat f(\rho n_{\theta_j})$，负频率 $\sigma=-\rho$ 给 $\widehat f(\rho n_{\theta_{j+N}})$。所以 $N$ 条带符号的频率直线，给每个圆 $2N$ 个等距样本。记其索引代表集合为
$$
\mathcal I_N=\{-N,-N+1,\ldots,N-1\}.
$$

**命题 11.1（插值系数即混叠和）。** 定义
$$
c_k(\rho)=\frac1{2N}\sum_{j=0}^{2N-1}
    \widehat f(\rho n_{\theta_j})e^{-ik\theta_j},\qquad k\in\mathcal I_N.
$$
则
$$
c_k(\rho)=\sum_{\ell\in\mathbb Z}a_{k+2N\ell}(\rho). \tag{11.2}
$$
有限和 $F_N(\rho n_\theta)=\sum_{k\in\mathcal I_N}c_k(\rho)e^{ik\theta}$ 插值所有样本，且是这组角频率中唯一能插值的函数。若对每个 $\rho>0$，频谱只有 $|k|\le L$ 的角向波纹，且 $N>L$，则 $F_N=\widehat f$ 几乎处处。

**证明。** 代入（11.1），交换绝对收敛的级数与有限和。等距网格上 $(2N)^{-1}\sum_{j=0}^{2N-1}e^{i(m-k)\theta_j}$ 在 $m-k$ 被 $2N$ 整除时为 $1$，其余为 $0$，得（11.2）。同一个正交关系表明在 $\mathcal I_N$ 中的离散 Fourier 矩阵可逆，故反变换恰插值。若 $|k|\le L<N$，实际频率都落在集合中，各自没有其他非零同余项。

**例题 11.2（最高对称阶不一定看得见）。** 取
$$
\widehat f(\rho n_\theta)=i^N e^{-\rho^2}\rho^N\sin(N\theta).
$$
它是高斯乘一个多项式，因为 $\rho^N\sin(N\theta)=\operatorname{Im}(\xi_1+i\xi_2)^N$，且 $\widehat f(-\xi)=\overline{\widehat f(\xi)}$，故对应一幅非零的实 Schwartz 图。所有 $\theta_j$ 上 $\sin(N\theta_j)=0$，所以所测的每一张投影恒为零。上一个命题里的严格不等式不是书写习惯：若试图同时容纳 $+N$ 和 $-N$，它们落在同一个离散频率上。

## 11.2 角向平滑度怎样控制重建误差

令 $f_N$ 由 $F_N$ 取二维 $L^2$ Fourier 逆变换。这个逆变换存在，因为 Schwartz 图的任意方向切片关于 $\rho$ 快速衰减，$F_N$ 是有限角级数。对 $\gamma>0$ 定义角向半范数
$$
D_\gamma(f)^2=\frac1{2\pi}\int_0^\infty
        \sum_{k\in\mathbb Z}|k|^{2\gamma}|a_k(\rho)|^2\,\rho\,d\rho .
$$
在 $\gamma$ 为正整数时，这就是 $\partial_\theta^\gamma\widehat f$ 的 $L^2$ 范数平方除以 $(2\pi)^2$。写成非整数阶时只需按上式定义。从整数阶控制可见 Schwartz 图的 $D_\gamma(f)$ 有限，因为在频率平面 $\partial_\theta=-\xi_2\partial_{\xi_1}+\xi_1\partial_{\xi_2}$，有限次运算仍得 Schwartz 函数。

**定理 11.3（插值截尾与混叠误差）。** 若 $\gamma>1/2$，则
$$
\|f_N-f\|_2\le C_\gamma N^{-\gamma}D_\gamma(f),\qquad
 C_\gamma^2=1+2\sum_{\ell=1}^\infty (2\ell-1)^{-2\gamma}. \tag{11.3}
$$

**证明。** 角级数误差的系数分成两组：在 $\mathcal I_N$ 中的系数是 $\sum_{\ell\ne0}a_{k+2N\ell}(\rho)$，在集合外则是 $-a_k(\rho)$。后者平方和至多是 $N^{-2\gamma}\sum_{k\notin\mathcal I_N}|k|^{2\gamma}|a_k|^2$。对前者，因 $|k+2N\ell|\ge N(2|\ell|-1)$，加权 Cauchy–Schwarz 给出
$$
\left|\sum_{\ell\ne0}a_{k+2N\ell}\right|^2
\le 2 N^{-2\gamma}\left(\sum_{\ell=1}^\infty(2\ell-1)^{-2\gamma}\right)
 \sum_{\ell\ne0}|k+2N\ell|^{2\gamma}|a_{k+2N\ell}|^2 .
$$
对 $k\in\mathcal I_N$ 求和时，每个外部频率恰好出现一次。两组平方和相加，再按角向 Parseval、平面 Plancherel 和极坐标的 $\rho\,d\rho\,d\theta$ 积分，得（11.3）。

这不是仅把大阶数删掉的正交投影：大阶数的分量还可能进入低阶系数。这里的界利用角度正则性；它与第八章控制径向频带截断的界不同。例如圆对称图像的 $D_\gamma$ 为零，径向频谱却不必是带限的。

## 11.3 角度已离散，径向噪声仍须另控

假定第 $j$ 张投影被加入 $e_j\in L^2(\mathbb R_s)$，$0\le j<N$。定义离散角度加权噪声
$$
\delta_N^2=\frac\pi N\sum_{j=0}^{N-1}\|e_j\|_2^2.
$$
沿前式插值频率，只保留 $|\xi|\le B$，记从纯净和含噪投影分别得到的结果为 $f_{N,B}$、$f_{N,B}^{\,e}$。

**命题 11.4（径向带限噪声界）。** 对 $B>0$，
$$
\|f_{N,B}^{\,e}-f_{N,B}\|_2\le
                  \sqrt{B/(2\pi)}\,\delta_N . \tag{11.4}
$$
若 $f\in\mathcal S(\mathbb R^2)$ 且 $\gamma>1/2,\eta>0$，则总误差至多为
$$
\sqrt{B/(2\pi)}\,\delta_N
       +C_\gamma N^{-\gamma}D_\gamma(f)
       +B^{-\eta}\||D|^\eta f\|_2.
$$

**证明。** 在每个 $\rho$ 的频率圆，噪声样本是 $\widehat e_j(\rho)$ 及 $\widehat e_j(-\rho)$。有限正交关系给插值系数平方和等于 $2N$ 个样本模方之和除以 $2N$。由角级数 Parseval 和平面 Plancherel，重建噪声的平方范数为
$$
\frac1{4\pi N}\int_0^B\sum_{j=0}^{N-1}
  (|\widehat e_j(\rho)|^2+|\widehat e_j(-\rho)|^2)\,\rho\,d\rho .
$$
上式中将 $\rho$ 换成其上界 $B$，再用一维 Plancherel 即得（11.4）。相对于 $f$，剩余误差分解为“在频率圆盘内保留的 $f_N-f$”和“$f$ 在圆盘外的频率尾巴”：前者由（11.3）界住，后者由第八章命题 8.3 界住。三角不等式给结论。

本章只把角度离散化，把探测器的距离变量 $s$ 仍视为连续。它不是所有离散成像误差的通用公式；径向离散、几何偏差和光子统计需要分别建模。平行束采样与更一般的采样设计可参阅 [Natterer，《The Mathematics of Computerized Tomography》](https://doi.org/10.1137/1.9780898719284)。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**11.1** 对 $\widehat f(\xi)=e^{-|\xi|^2}$，证明只需一张投影就能在圆对称图像类中准确重建。写出对应的空间图像 $f$。

</div>

<div data-mb-exercise="ch11-ex02">

**11.2** 取 $\widehat f(\rho n_\theta)=\rho^2 e^{-\rho^2}\cos(2\theta)$。求 $N=1,2,3$ 时 $F_N(\rho n_\theta)$。说明 $N=2$ 的插值在采样点虽正确，在中间角度却给出了不同频谱。

</div>

<div data-mb-exercise="ch11-ex03">

**11.3** 取仅在 $1<\rho<2$ 支撑的非零光滑函数 $A(\rho)$，令 $\widehat f(\rho n_\theta)=A(\rho)e^{i2N\theta}$。算出 $F_N$、$\|f_N-f\|_2/D_\gamma(f)$。为什么在统一的角向半范数界下，不能把（11.3）的 $N^{-\gamma}$ 改为更快的代数阶？

</div>

<div data-mb-exercise="ch11-ex04">

**11.4** 固定 $N$。构造一列 Schwartz 图，使 $D_{1/2}$ 有界、$\|f\|_2$ 有界，但角插值后的 $\|f_N\|_2$ 发散。提示：把角阶 $2N,4N,\ldots,2NM$ 叠在一起，选振幅 $1,1/2,\ldots,1/M$，再作归一化。

</div>

<div data-mb-exercise="ch11-ex05">

**11.5** 对 $N=1$ 的带限重建，以及任意 $\epsilon\in(0,B)$，构造实波形噪声 $e_0$ 使（11.4）左侧至少是 $\sqrt{(B-\epsilon)/(2\pi)}\,\delta_1$。这说明哪一个噪声常数不能在此模型中统一减小？

</div>
