# 第八章　同样的振动谱带，为什么还要看振幅的相位

前几章让轻珠和重珠交替排列。这次让珠子的质量完全一样，却用软、硬两种弹簧交替连接：频带中间同样会留下空档。更有意思的是，若把每格内部用的软、硬弹簧互换，频带位置一点不变，两个质点的相对相位却走出了不同的一圈。只给出频带图，还不够说明在哪一头截断会留下什么。

## 8.1 保持质量不变，改让弹簧交替

第 $n\in\mathbb Z$ 格的两珠位移记为 $u_n,v_n$，各质量 $m>0$。格内连接 $u_n,v_n$ 的劲度是 $k_{\mathrm{in}}>0$；格间连接 $v_n,u_{n+1}$ 的劲度是 $k_{\mathrm{out}}>0$，并记
$$
k_\Sigma=k_{\mathrm{in}}+k_{\mathrm{out}}.
$$
只讨论沿链方向的线性小振动。弹簧力为劲度乘两端位移差，所以
$$
\begin{aligned}
m\ddot u_n&=k_{\mathrm{in}}v_n+k_{\mathrm{out}}v_{n-1}-k_\Sigma u_n,\\
m\ddot v_n&=k_{\mathrm{in}}u_n+k_{\mathrm{out}}u_{n+1}-k_\Sigma v_n .
\end{aligned} \tag{8.1}
$$
取相位 $\theta\in[-\pi,\pi]$，令 $(u_n,v_n)=(U,V)e^{i(n\theta-\omega t)}$，实运动取实部。为方便下章处理边界，本章用 $\lambda=m\omega^2$ 记谱参数，而不是第七章直接用的 $\omega^2$。

**命题 8.1（体矩阵和两条频带）。** 写
$$
h(\theta)=k_{\mathrm{in}}+k_{\mathrm{out}}e^{-i\theta},\qquad
D(\theta)=
\begin{pmatrix}
 k_\Sigma&-h(\theta)\\
 -\overline{h(\theta)}&k_\Sigma
\end{pmatrix}. \tag{8.2}
$$
非零 Bloch 振幅恰为 $D(\theta)$ 的特征向量，对应
$$
\lambda_\pm(\theta)=k_\Sigma\pm |h(\theta)|.
$$
两条 $\omega^2$ 频带分别是
$$
\left[0,\frac{2\min(k_{\mathrm{in}},k_{\mathrm{out}})}m\right],
\qquad
\left[\frac{2\max(k_{\mathrm{in}},k_{\mathrm{out}})}m,\frac{2k_\Sigma}m\right]. \tag{8.3}
$$
两劲度不同恰好产生一个开谱隙，藏在其正中间的参数是 $\lambda=k_\Sigma$。

**证明。** 在（8.1）内，$v_{n-1}$ 和 $u_{n+1}$ 分别贡献 $e^{-i\theta}$ 和 $e^{i\theta}$，故系数矩阵正是（8.2）。其特征方程为 $(k_\Sigma-\lambda)^2=|h|^2$。又有
$$
|h|^2=k_{\mathrm{in}}^2+k_{\mathrm{out}}^2
+2k_{\mathrm{in}}k_{\mathrm{out}}\cos\theta.
$$
因此 $|h|$ 在 $[0,\pi]$ 上从 $k_\Sigma$ 降到 $|k_{\mathrm{in}}-k_{\mathrm{out}}|$，连续取遍中间值；按 $\lambda=m\omega^2$ 改写即得（8.3）。若两劲度相同，两频带在 $\theta=\pi$ 接合；这时只是在用两珠一格表示一条完全均匀的链。

## 8.2 低频斜率和相对相位并非一回事

**命题 8.2（声学支的低频斜率）。** 若相邻两格的物理距离为 $d>0$，物理波数为 $\theta/d$，则低频支满足
$$
\omega_-(\theta)=
\sqrt{\frac{k_{\mathrm{in}}k_{\mathrm{out}}}{2m k_\Sigma}}\,
|\theta|+O(|\theta|^3)
\quad(\theta\to0).
$$
因此正小波数一侧的速度极限为 $d\sqrt{k_{\mathrm{in}}k_{\mathrm{out}}/(2m k_\Sigma)}$。

**证明。** 在零点展开 $\cos\theta=1-\theta^2/2+O(\theta^4)$，得 $|h|^2=k_\Sigma^2-k_{\mathrm{in}}k_{\mathrm{out}}\theta^2+O(\theta^4)$。对正平方根展开后，
$$
k_\Sigma-|h|=\frac{k_{\mathrm{in}}k_{\mathrm{out}}}{2k_\Sigma}\theta^2+O(\theta^4).
$$
除以 $m$ 再取正平方根即得频率。系数是正数，而且去掉 $|\theta|$ 后的因子在零点附近有光滑延拓，所以在 $\theta>0$ 一侧按波数求导也给所述极限。

这一系数只含 $k_{\mathrm{in}}$、$k_{\mathrm{out}}$ 的对称组合。然而，当 $h(\theta)\ne0$ 时，两条分支上可选的单位振幅是
$$
(U_-,V_-)=\frac1{\sqrt2}\big(h/|h|,1\big),\qquad
(U_+,V_+)=\frac1{\sqrt2}\big(h/|h|,-1\big).
$$
可直接乘（8.2）核对。分支频率只含 $|h|$，而两珠的相对相位要看 $h/|h|$。在 $h=0$ 处矩阵退化成标量，不能再按这些公式给两个分支选出独立的相位关系。

## 8.3 把相对相位跟完一整圈

对 $k_{\mathrm{in}}\ne k_{\mathrm{out}}$，令 $\phi(\theta)$ 为 $h(\theta)/|h(\theta)|$ 在 $0\le\theta\le2\pi$ 上的连续辐角，即 $e^{i\phi(\theta)}=h(\theta)/|h(\theta)|$。只要 $\phi$ 连续，可以跨过通常的主值分界。总变化 $(\phi(2\pi)-\phi(0))/(2\pi)$ 是整数，称为本胞元约定下的绕数。另选连续辐角只会使其整体加一个 $2\pi$ 的整数倍，故总变化一样。

**命题 8.3（开隙时的绕数）。** 在（8.2）的胞元约定下，若 $k_{\mathrm{in}}>k_{\mathrm{out}}$，绕数为零；若 $k_{\mathrm{in}}<k_{\mathrm{out}}$，绕数为 $-1$。两劲度相等时，$h(\pi)=0$，不定义此绕数。

**证明。** 若 $k_{\mathrm{in}}>k_{\mathrm{out}}$，则 $h(\theta)$ 的实部恒正，可在 $(-\pi/2,\pi/2)$ 内选连续辐角，起点和终点相同。若 $k_{\mathrm{in}}<k_{\mathrm{out}}$，分解
$$
h(\theta)=e^{-i\theta}\big(k_{\mathrm{out}}+k_{\mathrm{in}}e^{i\theta}\big).
$$
括号里的量实部恒正，连续辐角的总变化仍为零；外部因子 $e^{-i\theta}$ 的连续辐角总变化是 $-2\pi$，所以绕数为 $-1$。最后一句由直接代入 $\theta=\pi$ 得到。

**例题 8.4（频率图相同，格子从另一根弹簧开始）。** 若改用 $(v_n,u_{n+1})$ 作一格，格内、格间劲度互换，新函数 $h_{\rm new}(\theta)=k_{\mathrm{out}}+k_{\mathrm{in}}e^{-i\theta}=e^{-i\theta}\overline{h(\theta)}$。所以 $|h_{\rm new}|=|h|$，频带完全相同；两个绕数却分别为 $w$ 和 $-1-w$。在无限链上只是换了一个胞元约定。讨论半链时，必须同时说明从哪根键截断、截断处保留怎样的力条件，不能孤立地把某个绕数当作不随选格改变的频率标签。

这类去掉常数对角项后的交替键矩阵与 [Su、Schrieffer、Heeger 的原始模型](https://doi.org/10.1103/PhysRevLett.42.1698) 有同样的两分量代数结构。本章算的是经典位移和弹簧力，不把该论文的电子模型物理量直接搬过来。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**8.1** 取 $m=2,\ k_{\mathrm{in}}=1,\ k_{\mathrm{out}}=4$。写出两条 $\omega^2$ 频带、谱隙中点及绕数。若交换两劲度，哪些答案改变？

</div>

<div data-mb-exercise="ch08-ex02">

**8.2** 已知一条此类链的 $m$、声学支上端与光学支下端的频率平方分别为 $a,b$，其中 $0<a<b$。求 $\{k_{\mathrm{in}},k_{\mathrm{out}}\}$ 及光学带上端。再解释为什么整条频率图也无法告诉你哪一根在格内。

</div>

<div data-mb-exercise="ch08-ex03">

**8.3** 比较 $\theta=0$ 与 $\theta=\pi$ 时上下两支的振幅关系。说明当格内弹簧由硬于格间变为软于格间时，为什么在 $\theta=\pi$ 处的上下支振幅关系互换。

</div>

<div data-mb-exercise="ch08-ex04">

**8.4** 设 $k_{\mathrm{in}}=3,\ k_{\mathrm{out}}=4,\ \theta=\pi/2$。求 $\lambda_\pm$ 及各自一个单位特征向量；再比较换胞元后的 $\lambda_\pm$ 与 $h/|h|$。

</div>

<div data-mb-exercise="ch08-ex05">

**8.5** 对劲度 $k_{\mathrm{in}},k_{\mathrm{out}}$ 的两根弹簧串联，求静力等效劲度 $k_{\rm eff}$。说明按每格质量 $2m$、格距 $d$ 所得的均匀等效链低频速度，与命题 8.2 完全一致，但这不能保证两链在任意频率的色散相同。

</div>
