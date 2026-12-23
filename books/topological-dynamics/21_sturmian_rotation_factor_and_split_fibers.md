# 第二十一章　从双侧字块恢复旋转相位

第七章通过圆周旋转写出一条双侧二元序列，又用相位弧数清了它的有限字块。不过编码在分界点不连续，从圆周到移位的这条箭头不能直接作为连续因子。这里换一个方向：从给定序列读取越来越长的窗口，每次找回一段相位闭弧，再把这些弧缩到一个点。沿分界轨道，有两个序列会恢复出同一个相位；我们逐项算出它们究竟在哪两位不同，并用这个区别解释移位为什么不等度连续，而旋转仍是它的最大等度连续因子。

## 21.1　相位弧组成一个逐层变细的网

固定无理数 $0<\alpha<1$。沿用[第七章](07_minimality_and_sturmian_coding.md)的二元编码，写作
$$
c_\alpha(\theta)_j=\lfloor\theta+(j+1)\alpha\rfloor-\lfloor\theta+j\alpha\rfloor,
\quad j\in\mathbb Z,\qquad \theta\in\mathbb T=\mathbb R/\mathbb Z .
$$
用任意实代表算均相同。令 $\sigma u$ 的第 $j$ 项为 $u_{j+1}$，则 $\sigma c_\alpha(\theta)=c_\alpha(\theta+\alpha)$。把所有这些编码取闭包，得到同一个极小移位 $X_\alpha$：第七章给每条编码的轨道闭包相同，因而所有编码都在其中，反过来也包含一条编码的整个轨道。

给定窗口 $[-m,m]$，其切点集是
$$
B_m=\{-j\alpha\bmod 1:-m\le j\le m+1\}.
$$
这是因为读这个窗口等价于先把相位减 $m\alpha$，再读从零开始的 $2m+1$ 项。第七章的前缀和计算证明，每一个允许字块对应 $B_m$ 切出的一条半开弧，且不同字块的弧不同。记所对应的弧为 $J_m(u)$，其中 $u\in X_\alpha$ 给出了这个窗口。由于 $u$ 是编码的极限，每个有限窗口确由某相位实现。在 $0$ 附近用圆周上的正向来理解半开区间，不把端点环绕成两份坐标。

**定理 21.1（连续相位因子）。** 对每个 $u\in X_\alpha$，闭弧 $\overline{J_m(u)}$ 的交恰有一点，记作 $\pi_\alpha(u)$。这定义了连续满射，满足
$$
\pi_\alpha(c_\alpha(\theta))=\theta,\qquad
\pi_\alpha\circ\sigma=R_\alpha\circ\pi_\alpha,\qquad
R_\alpha(\theta)=\theta+\alpha .
$$

**证明。** 能产生大窗口的相位也能产生短窗口，所以这些弧及其闭包都嵌套。所有切点的并在圆周中稠密，因为无理旋转的轨道稠密；对任一 $\varepsilon>0$，从中选出有限个切点组成 $\varepsilon$ 网，再取 $m$ 大到都已出现。此后最长相邻间隙不超过 $2\varepsilon$，否则间隙中点会离每个切点超过 $\varepsilon$。故闭弧的直径一致趋零。由紧致性嵌套交非空，由直径趋零它只能有一点。

若两个序列在 $[-m,m]$ 内字块相同，它们的相位落在同一闭弧内；用一致的直径界得 $\pi_\alpha$ 连续。真实编码的相位属于每个对应的半开弧，故 $\pi_\alpha(c_\alpha(\theta))=\theta$，给出满射。移位与旋转的关系已在真实编码上逐坐标成立，这些编码在 $X_\alpha$ 中稠密，两侧又连续，故等式延拓到全空间。注意证明没有假定不连续的编码映射本身可以作连续逆。

## 21.2　什么时候一个相位有两条纸带

记 $\mathcal O_\alpha=\{-j\alpha\bmod 1:j\in\mathbb Z\}$。它是分界点所在的那一条可数旋转轨道。对 $\theta\in\mathcal O_\alpha$，存在唯一整数 $k$ 使 $\theta+k\alpha=0\bmod1$。

**命题 21.2（精确纤维）。** 若 $\theta\notin\mathcal O_\alpha$，$\pi_\alpha^{-1}(\theta)$ 只有 $c_\alpha(\theta)$。若 $\theta\in\mathcal O_\alpha$，纤维恰有两个点 $c_\alpha^-(\theta)$、$c_\alpha^+(\theta)$，分别为从负、正方向趋于 $\theta$ 的编码极限。两者除 $k-1,k$ 两位外完全相同，该位置对分别为 $01$、$10$。原定义的半开约定选的是 $c_\alpha^+(\theta)$。

**证明。** 当 $\theta$ 不在切点轨道上时，每一位的地板差都在其附近保持常值（邻域可以依赖于该位），所以相位趋于 $\theta$ 时，逐个有限窗口都稳定到原编码。

在 $\theta\in\mathcal O_\alpha$ 处，取实坐标使 $y=\theta+k\alpha$ 靠近零（减去一个共同的整数无影响）。只有第 $k-1,k$ 两位的某个地板函数会跳变；$\lfloor y-\alpha\rfloor=-1$、$\lfloor y+\alpha\rfloor=0$ 在两侧都成立，而 $\lfloor y\rfloor$ 从左侧的 $-1$ 跳到右侧的 $0$。所以这两位为
$$
\bigl(\lfloor y\rfloor+1,\ -\lfloor y\rfloor\bigr),
$$
由此读出所述顺序。其他各位沿两侧相同，故两个极限确实存在并属于 $X_\alpha$，连续性又使它们同在该纤维中。

反过来，若 $\pi_\alpha(u)=\theta$，就取真实编码 $c_\alpha(\theta_i)\to u$。因连续恢复相位，有 $\theta_i\to\theta$。对于异常相位，或有无穷多个 $\theta_i$ 等于该点，或有一个子列从固定的一侧逼近；对应编码极限必为上面两个之一。普通相位上则只有原编码。这证明没有第三个纤维点。

单点纤维在 $X_\alpha$ 中稠密：每个非空圆柱集含一个由非空相位弧内部得到的序列，可在那条开弧中避开可数轨道 $\mathcal O_\alpha$。在测度意义下甚至可以去掉所有两点纤维。第八章给出的唯一不变概率是 $c_{\alpha*}\lambda$，其中 $\lambda$ 为圆周长度测度；$\pi_\alpha c_\alpha=\mathrm{id}$ 给出 $\pi_{\alpha*}(c_{\alpha*}\lambda)=\lambda$。因此 $\pi_\alpha^{-1}(\mathcal O_\alpha)$ 测度为零。限制到它及原圆周异常轨道的补集，原编码和相位因子是两个互逆的 Borel 映射，并且保持动力学与测度。这里的测度同构没有抹掉两个拓扑空间的差异。

## 21.3　有时距离会趋零，有时永远不会

把移位上的兼容度量取为
$$
d_X(u,v)=\sum_{j\in\mathbb Z}2^{-|j|}|u_j-v_j|.
$$
称两个点正向**近接**，若存在 $n_\ell\to+\infty$ 使 $d_X(\sigma^{n_\ell}u,\sigma^{n_\ell}v)\to0$。若相位相同，命题 21.2 说明它们若不是同一点，也只在两个固定位置不同；向前移位将这些位置一起推到远负方向，距离趋零。若相位不同，旋转保持两种相位的圆周距离恒不变，而 $\pi_\alpha$ 在紧空间上一致连续。因此这对序列不可能正向近接。于是近接恰好就是相位相同，这里不需要笼统假定任一系统的近接关系都是等价关系。

**推论 21.3（最大等度连续因子）。** 圆周旋转是 $X_\alpha$ 的最大等度连续因子：从 $X_\alpha$ 到任一紧度量等度连续同胚系统的连续因子，唯一地经 $\pi_\alpha$ 分解。

**证明。** 设 $\varphi:X_\alpha\to Y$ 为因子，目标同胚 $S$ 的所有整数次幂构成等度连续族。若 $u,v$ 在同一相位纤维，则它们正向近接；由连续性，其像也正向近接。但在这种等度连续系统中，不同点不能正向近接：若 $S^{n_\ell}y,S^{n_\ell}y'$ 任意接近，对这两点同时施 $S^{-n_\ell}$，由同一等度连续模量知原来的距离也任意小。因此 $\varphi$ 在每个纤维上常值，可以定义 $\overline\varphi(\theta)=\varphi(u)$ 对任一 $\pi_\alpha(u)=\theta$。连续性来自 $\pi_\alpha$ 是紧空间到 Hausdorff 空间的满射，故是商映射；交织和唯一性由满射性得到。而圆周旋转本身是等距的，因此确实是一个等度连续因子。可对照 [Donoso 等，*On automorphism groups of low complexity minimal subshifts*](https://www.dim.uchile.cl/~sdonoso/Autos.pdf#page=7) 中用 Sturmian 移位说明的等度连续因子。

## 习题

[查看本章题解](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 分别取 $\theta=0$ 与 $\theta=-2\alpha$。标出两个纤维点的不同位置，计算两种极限在这些位置的字块。核对移位一次以后异常相位和不同位置如何一起改变。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 取相位 $0$ 的两个纤维点 $u,v$，求所有 $n\ge0$ 时 $d_X(\sigma^n u,\sigma^n v)$。再利用这些点说明移位的全体整数次幂并不等度连续。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 取 $\alpha=(\sqrt5-1)/2$。已知一个序列从第零位开始的前三位是 $101$，可把相位限制在哪条闭弧？若第四位为 $0$，区间怎样变小？若为 $1$ 呢？说明为什么两个闭弧可以共享一个端点，仍不违反纤维定理。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 证明 $\pi_\alpha:X_\alpha\to\mathbb T$ 没有连续截面 $g$（即 $\pi_\alpha g=\mathrm{id}$）。提示：直接考察 $X_\alpha$ 中连通集在每个坐标上的像。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 设 $C\subset X_\alpha$ 是一个非空的有限窗口圆柱集。证明 $C$ 中既有单点纤维中的点，也有两点纤维中的点，但后者只构成一个零测集。说明密度与测度大小在此例中怎样并存。

</div>
