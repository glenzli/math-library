# 第二十章　采样位置有一点漂移，小波还能不能稳定重建

上一章把每一尺度上的读数变成整数频率的 Fourier 系数，全局因平方分割而恰好保能量。现在移动这些平移位置：各位置的偏移可以不同，因而不能把它们吸收到同一个 Fourier 相位里。要保住重建，与其逐个估计原子移动后的误差，不如控制整排系数因为移动而改变了多少。

## 20.1 在每个尺度上看同一份位置尺度

沿用第十九章的 Parseval 小波及 Fourier 约定。设 $\widehat\psi$ 的支撑包含在 $[-B,B]$，其中 $0<B\le1/2$。将平移参数 $k$ 改为 $k+\delta_{j,k}$，定义
$$
 \widetilde\psi_{j,k}(x)=2^{j/2}\psi(2^j x-k-\delta_{j,k}),\qquad
 \widetilde A f=(\langle f,\widetilde\psi_{j,k}\rangle)_{j,k}.
$$
若 $|\delta_{j,k}|\le\rho$，物理位置移动的距离就是 $2^{-j}|\delta_{j,k}|\le2^{-j}\rho$；它相对该尺度的原格距 $2^{-j}$ 具有同一个上界。这里小数 $\rho$ 不是每个尺度都移动同一米数。

**定理 20.1（微扰的整体分析算子界）。** 令 $\epsilon=e^{2\pi B\rho}-1$，则
$$
 \|\widetilde A f-Af\|_{\ell^2}\le\epsilon\|f\|_{L^2}.
 \tag{20.1}
$$
因此若 $\epsilon<1$，移动后仍是框架，界可取
$$
 a=(1-\epsilon)^2,\qquad b=(1+\epsilon)^2,\qquad
 a\|f\|_2^2\le\|\widetilde A f\|_{\ell^2}^2\le b\|f\|_2^2 .
 \tag{20.2}
$$
比如一般只知 $B=1/2$ 时，$\rho<(\log 2)/\pi$ 足够。该常数只是一条充分界，不宣称为临界值。

**证明。** 写 $G_j$ 为 (19.2) 中的一个尺度上的频域信号。每个系数的差是在 Fourier 积分内插入 $e^{2\pi\mathrm i\delta_{j,k}\eta}-1$。按幂级数展开，对任一 $m\ge1$，该阶系数阵列可写成
$$
 \left(\frac{(2\pi\mathrm i\delta_{j,k})^m}{m!}
       \int_{-1/2}^{1/2}\eta^m G_j(\eta)e^{2\pi\mathrm i k\eta}\,d\eta\right)_k .
$$
其中 $\delta_{j,k}^m$ 只对系数作逐项相乘，范数不超过 $\rho^m$；其余积分阵列由 Fourier 级数 Parseval 估成 $\|\eta^m G_j\|_2\le B^m\|G_j\|_2$。于是所有阶数的 $\ell^2_k$ 范数之和不超过 $\epsilon\|G_j\|_2$，故幂级数在这个系数空间绝对收敛；由于每项积分里的指数级数也一致收敛，它正是所需差值。最后对尺度作平方和，并用上一章的能量分割 $\sum_j\|G_j\|_2^2=\|f\|_2^2$，得到 (20.1)。从 $A$ 的等距性和三角不等式的正反两式，即得 (20.2)。

如果每个尺度上的所有 $k$ 恰好都移动同一个 $\delta_j$，可以直接把相位并进 $G_j$，没有模长变化，因而仍然严格保能量，甚至不要求 $\delta_j$ 小。这种相干移动与独立漂移须分开理解；上面的统一上界是防备位置间互不协调的漂移。

## 20.2 合成不变和按新位置校正，是两种选择

若仍用原分析 $A$ 的伴随 $A^*$ 合成新数据，则
$$
 \|A^*\widetilde A f-f\|_2
 =\|A^*(\widetilde A-A)f\|_2\le\epsilon\|f\|_2.
 \tag{20.3}
$$
这提供快速近似，但通常不精确。若实际的新位置已知，改用新分析算子对应的框架算子 $S=\widetilde A^*\widetilde A$。它自伴，满足 $aI\le S\le bI$；下界给出 $\|Sf\|_2\ge a\|f\|_2$，所以值域闭，而且其正交补是自伴算子的零空间，后者为零。于是 $S$ 可逆。

**命题 20.2（校正迭代与读数噪声）。** 固定观测阵列 $y\in\ell^2$，记 $f_\star=S^{-1}\widetilde A^*y$。从任意 $f_0$ 出发，取 $\gamma=2/(a+b)$，迭代
$$
 f_{n+1}=f_n+\gamma\widetilde A^*(y-\widetilde A f_n).
 \tag{20.4}
$$
它以比率不超过 $(b-a)/(b+a)$ 向 $f_\star$ 收敛。若 $y=\widetilde A f+e$，则 $\|f_\star-f\|_2\le\|e\|_{\ell^2}/\sqrt a$。

**证明。** $f_\star$ 满足 $Sf_\star=\widetilde A^*y$，迭代误差为 $(I-\gamma S)^n(f_0-f_\star)$。由自伴算子的二次型上下界，$I-\gamma S$ 的范数至多 $\max\{|1-\gamma a|,|1-\gamma b|\}=(b-a)/(b+a)$。另一方面，$\widetilde A S^{-1}\widetilde A^*$ 是到 $\operatorname{ran}\widetilde A$ 的正交投影：它自伴幂等，在该值域上为恒等。设 $u=S^{-1}\widetilde A^*e$，则
$$
 \sqrt a\|u\|_2\le\|\widetilde A u\|_{\ell^2}\le\|e\|_{\ell^2},
$$
即得较直接以 $\|S^{-1}\|\|\widetilde A^*\|$ 算更好的噪声上界。

算法中的上、下界用于证明收敛与稳定，而非声称可以用它们读出真实采样误差的具体形状。若新位置没有被记录，只能用 (20.3) 之类的近似控制；若新位置已知，可以校正模型，但仍无法从任意噪声中恢复无需付代价的精确信号。

## 习题

[查看本章题解](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**20.1** 如果只知 $B=1/2$ 且每个平移偏移至多 $1/10$ 个该尺度的格距，计算 (20.2) 给出的上下界以及旧合成的相对误差界。先写精确式，再给近似数。

</div>

<div data-mb-exercise="ch20-ex02">

**20.2** 每个尺度上的所有平移都加同一个常数 $\delta_j$，且尺度间可不同；不要求 $\delta_j$ 有统一上界。证明这时总系数能量严格不变，解释为何不反驳定理 20.1 的充分条件。

</div>

<div data-mb-exercise="ch20-ex03">

**20.3** 对 $y=\widetilde A f+e$，如果不作新位置迭代而直接用旧 $A^*$ 合成，求精确的估计形式（区分位置偏移和测量误差）。若用新位置作正则框架反演，哪一项消失、测量误差的系数怎样变？

</div>

<div data-mb-exercise="ch20-ex04">

**20.4** 假定根据 (20.1) 已验证 $\epsilon\le1/4$。任选定理的保守 $a,b$，算 (20.4) 的步长、误差收缩率与噪声放大上界。若 $f_0=0$，给出 $f_n-f_\star$ 的范数界。

</div>

<div data-mb-exercise="ch20-ex05">

**20.5** 若第 $j$ 层各偏移至多为 $\rho_j$，从证明给出不把它们全换成同一个 $\rho$ 的分尺度误差界。若某信号在每个有位置偏移的尺度上乘窗后的能量都为零，实际分析误差是什么？

</div>
