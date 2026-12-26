# 第三十四章　只检查有限个 Chebyshev 角节点，怎样认证全区间的误差

上一章给出了两个锐导数不等式。若在区间上均匀取样，Markov 界表明需要二次于多项式次数的点数才能获得一个统一的范数包围；但 Chebyshev 角度坐标上的 Bernstein 界只按次数一次增长。本章利用强 Bernstein 不等式进一步得到锐化的余弦型比较，建立有限节点的全区间范数证书，并把输入样本误差、符号边界和非多项式残差一起纳入明晰的误差计算。所有证书都是确定性上、下界，不把高密度绘图误当成严格验证。

## 34.1　先看均匀实坐标的简单证书

设 $p$ 是 $[-1,1]$ 上次数至多 $n\ge1$ 的实多项式，记 $M=\|p\|_\infty$。取节点集合 $X$，覆盖半径

$$
 \delta_x=\max_{x\in[-1,1]}\min_{s\in X}|x-s|,
 \qquad m_X=\max_{s\in X}|p(s)|.
$$

取某个 $x_0$ 使 $|p(x_0)|=M$，并取距它最近的 $s\in X$。由 Markov 界和中值不等式 $M\le m_X+n^2M\delta_x$。所以

$$
 m_X\le M\le\frac{m_X}{1-n^2\delta_x}
 \quad\text{只要 }n^2\delta_x<1 .
 \tag{34.1}
$$

例如在 $[-1,1]$ 取 $N$ 个等长小区间的全部 $N+1$ 个端点作为网格，$\delta_x=1/N$。要保证 (34.1) 分母正，需 $N>n^2$，若希望分母至少 $1/2$，需 $N\ge2n^2$。这说明单纯使用全域导数界的均匀网格证书可能过密，因为最坏导数增长主要发生在端点附近。

## 34.2　角度坐标上的反余弦 Lipschitz 性

设实三角多项式 $T$ 次数不超过 $n$，$M=\|T\|_\infty>0$。定理33.2 的强形式给

$$
 |T'(\theta)|\le n\sqrt{M^2-T(\theta)^2}.
$$

形式上似乎可以直接对 $\arccos(T/M)$ 求导，然而在 $T=\pm M$ 处反余弦的导数无界，需先正规化。

**引理 34.1（角差比较）。** 函数

$$
 \Phi(\theta)=\arccos\bigl(T(\theta)/M\bigr)
$$

在实直线上是 $n$-Lipschitz 的。

**证明。** 任取 $M_1>M$，定义 $\Phi_{M_1}(\theta)=\arccos(T(\theta)/M_1)$，其处处可微。由链式法则及强 Bernstein 界，

$$
 |\Phi_{M_1}'(\theta)|
 \le\frac{n\sqrt{M^2-T(\theta)^2}}
           {\sqrt{M_1^2-T(\theta)^2}}\le n .
$$

故 $\Phi_{M_1}$ 为 $n$-Lipschitz。对任意两点的 Lipschitz 不等式令 $M_1\downarrow M$，利用反余弦在闭区间 $[-1,1]$ 上的连续性，得到 $\Phi$ 的同一 Lipschitz 界。证毕。

若在某 $\theta_0$ 处 $T(\theta_0)=M$，则 $\Phi(\theta_0)=0$，否则当 $|T(\theta_0)|=M$ 且 $T(\theta_0)=-M$，先将 $T$ 取负（不改范数）。由引理，

$$
 T(\theta)\ge M\cos(n|\theta-\theta_0|)
 \quad\text{当 }n|\theta-\theta_0|\le\pi
 \text{ 且 }T(\theta_0)=M .
 \tag{34.2}
$$

因为 $\Phi$ 取值于 $[0,\pi]$，该范围内余弦非增，故结论成立。若距离更大，式 (34.2) 不应未经限制继续应用余弦的单调性。

## 34.3　Chebyshev 角网格的范数证书

取 $T(\theta)=p(\cos\theta)$，它在 $\theta\in[0,\pi]$ 的范数已等于 $M$。设一组角度节点 $\theta_j\in[0,\pi]$ 覆盖该区间，令

$$
 \delta_\theta=\max_{\theta\in[0,\pi]}\min_j|\theta-\theta_j|,
 \quad x_j=\cos\theta_j,\quad m_{\Theta}=\max_j|p(x_j)|.
$$

**定理 34.2（角度网格的余弦范数证书）。** 若 $n\delta_\theta<\pi/2$，则

$$
 m_\Theta\le M\le
 \frac{m_\Theta}{\cos(n\delta_\theta)}.
 \tag{34.3}
$$

**证明。** 若 $M=0$，结论显然。否则取 $|T(\theta_0)|=M$，整体翻号使其值为正，在最近角节点上使用 (34.2) 得

$$
 |p(x_j)|\ge M\cos(n|\theta_j-\theta_0|)
          \ge M\cos(n\delta_\theta).
$$

因分母严格正，移项得上界；下界由节点位于定义区间内直接得到。证毕。

特别取 Chebyshev–Lobatto 角网格 $\theta_j=j\pi/N$、$j=0,\ldots,N$，有 $\delta_\theta=\pi/(2N)$。对次数 $n<N$，

$$
 \|p\|_\infty\le
 \sec\left(\frac{n\pi}{2N}\right)
           \max_{0\le j\le N}|p(\cos(j\pi/N))|.
 \tag{34.4}
$$

因此只需 $O(n)$ 个节点即可获得任一固定大于一的范围因子。例如 $N=2n$ 给因子 $\sqrt2$，$N=4n$ 给因子 $\sec(\pi/8)$。相比完全均匀实坐标网格的 (34.1)，这个保证不需要 $O(n^2)$ 的节点。我们在此不声明 (34.4) 对整类实多项式及每个 $N$ 都达到最小可能因子；它是从强 Bernstein 推出的明确、可靠证书。

节点的实坐标分布在端点附近更密。其理由不是人为加强某个端点，而是 $x=\cos\theta$ 使代数多项式的变化速度在角度坐标里服从统一的次数一次导数界。

## 34.4　有限精度样本及符号认证

在实际计算中多项式可能只得到节点的有证明误差包围：

$$
 p(x_j)\in[\widetilde p_j-r_j,\widetilde p_j+r_j],
 \qquad r_j\ge0.
$$

定义

$$
 m_{\rm lo}=\max_j\max(0,|\widetilde p_j|-r_j),\qquad
 m_{\rm hi}=\max_j(|\widetilde p_j|+r_j).
$$

区间绝对值的不等式直接给 $m_{\rm lo}\le m_\Theta\le m_{\rm hi}$，代入定理34.2，

$$
 m_{\rm lo}\le\|p\|_\infty
     \le U:=\frac{m_{\rm hi}}{\cos(n\delta_\theta)} .
 \tag{34.5}
$$

在实际实现时，$\cos(n\delta_\theta)$ 的分母若只以近似数表示，应使用经验证为正的下界代替，以免浮点误差破坏上界方向；类似地 $m_{\rm hi}$ 需要向外取整。上式是数学证书，有限精度评估必须维持其不等式方向。

若关心的是 $p$ 在全区间是否非负，而不只是绝对值范数，则同时使用节点的有符号下、上界和三角 Bernstein 的 $\|T'\|_\infty\le nU$：

$$
 \min_j(\widetilde p_j-r_j)-nU\delta_\theta
 \ \le\ p(x)\ \le\
       \max_j(\widetilde p_j+r_j)+nU\delta_\theta
 \quad(x\in[-1,1]).
 \tag{34.6}
$$

具体证明是对任意 $x=\cos\theta$ 选相距至多 $\delta_\theta$ 的角节点，用导数界控制两个函数值之差，再代入该节点的区间。若下界严格正，就得到全区间严格正性的证书；若不够正，只表示这一证书未能证明，不等于已经出现负点。也可以对平移后的多项式 $p-c$ 使用 (34.5) 获得较小范数，进而在 (34.6) 中将导数界改为 $n\|p-c\|_\infty$ 的已证上界，因常数平移不改变导数。

## 34.5　非多项式目标的残差怎样使用这个证书

若 $p$ 是对未知函数 $f$ 的多项式近似，已知 $f$ 在 $[-1,1]$ 上为 $L_f$-Lipschitz，同时由 (34.5) 已认证 $\|p\|_\infty\le U$。如果节点处有残差上界 $|f(x_j)-p(x_j)|\le e_j$，则全区间残差满足

$$
 \|f-p\|_\infty
 \le \max_j e_j+(L_f+nU)\delta_\theta .
 \tag{34.7}
$$

证明：任意 $x=\cos\theta$ 取最近角节点 $x_j=\cos\theta_j$，有 $|\cos\theta-\cos\theta_j|\le|\theta-\theta_j|\le\delta_\theta$。因此

$$
 |f(x)-p(x)|
 \le |f(x_j)-p(x_j)|+
        L_f|\cos\theta-\cos\theta_j|
        +nU|\theta-\theta_j|,
$$

得到上界。若 $f$ 本身也是次数可知的多项式，则更好的方法是直接将残差 $r=f-p$ 视为一个多项式，按它的次数重新调用 (34.5)，不必分别求 $L_f$ 和 $U$。

若没有关于非多项式 $f$ 的平滑度、Lipschitz 常数或其他可验证的偏差控制条件，有限个节点值本身一般不能认证两节点间的残差。即使 $p$ 已完全知道，一个在节点间形成很窄峰值的连续 $f$ 仍能在这些节点上与 $p$ 一致。因此证书的有效性取决于所给函数类的前提，而不是取样点足够多这一视觉判断。

最后举一例：取 $n=10,N=40$，故 $n\delta_\theta=\pi/8$。若要不用数值计算三角函数也能得到明确有理安全因子，由 $\cos t\ge1-t^2/2$、$\pi^2<10$，

$$
 \cos(\pi/8)\ge1-\pi^2/128>59/64.
$$

于是 (34.5) 的上界可保守取 $U=(64/59)m_{\rm hi}$。这种用严格有理界代替近似常数的方式，适合证书需要避免未知舍入方向的场景。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　两种网格的覆盖要求。** 取次数 $n=100$。若使用均匀实节点且要求 (34.1) 的因子不超过二，需要多少等长小区间？若用 Chebyshev 角网格，为使 (34.4) 的因子不超过 $\sqrt2$，可选多少个小区间？

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　角度节点的误差包围。** 取 $n=10,N=40$，已知 $\max_j|\widetilde p_j|=1.2$，所有 $r_j\le0.01$。用第34.5节的有理因子给多项式范数的下界与上界。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　零节点值能否推出零多项式。** 设次数至多 $n$ 的多项式在 $N+1$ 个 Chebyshev–Lobatto 点上全部为零，且 $N>n$。使用 (34.4) 得结论，再给一个最简单的代数方法核对；若 $N=n-1$，结论是否仍成立？

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　正性证书。** 设 $n=4,N=32$，所有节点的经验证下界不小于 $2$，已认证 $\|p\|_\infty\le3$。用 (34.6) 给全区间的严格正下界。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　非多项式残差。** 设 $n=5,N=40$，所有节点残差不超过 $0.001$，目标函数的 Lipschitz 常数 $L_f=1$，已认证 $\|p\|_\infty\le2$。利用 (34.7) 给上界；说明如果不具备目标函数的任何变化约束，是否能从同样节点值独立推出该界。

</div>

[查看本章题解](SOLUTIONS.md#第三十四章)
