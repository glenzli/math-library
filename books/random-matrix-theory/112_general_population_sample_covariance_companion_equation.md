# 第一百一十二章　一般总体协方差的样本谱：伴随矩阵与 Silverstein 方程

第五章得到各向同性总体协方差的 Marchenko–Pastur 律，第十六章则考虑一个有限秩总体尖峰。若总体协方差在正比例的坐标方向上具有不同特征值，整体样本谱本身就会改变。我们将利用自由乘积矩公式证明一般紧支撑总体谱的极限，并通过交换 Gram 的两端来找到一个在整个上半平面都成立而且有唯一物理解的标量自洽方程。

## 112.1　总体与伴随 Gram 的两种归一化

令 $\Sigma_p$ 为确定 $p\times p$ Hermitian 非负矩阵，假设 $\|\Sigma_p\|\le M$ 且经验谱弱收敛于非负紧支撑概率测度 $H$。令 $p=p_n$ 随样本数增长，$p/n\to\gamma\in(0,\infty)$。取 $p\times n$ 标准复高斯矩阵 $X_n$，定义
$$
S_n=\frac1n\Sigma_p^{1/2}X_nX_n^*\Sigma_p^{1/2},
\qquad
\widetilde S_n=\frac1n X_n^*\Sigma_p X_n.
\tag{112.1}
$$
第一个矩阵是实际在 $p$ 维变量空间中的样本协方差；第二个是 $n$ 维样本空间中的伴随 Gram。二者是同一个矩形数据矩阵的两侧 Gram，具有完全相同的非零特征值及其重数，但可能有不同数量的零根。

设 $\nu_n,\underline{\nu}_n$ 分别为二者的经验谱，归一化维数分别为 $p,n$。则对任意有界连续函数 $f$，
$$
\int f\,d\underline\nu_n=\frac pn\int f\,d\nu_n+(1-p/n)f(0).
\tag{112.2}
$$
当 $p>n$，右边第二项系数为负，等式是两个真正经验谱之间的有符号线性关系，不是由非负混合系数组成的概率混合公式。

**定理 112.1（两种 Gram 的整体谱矩）。** 记总体谱矩 $h_j=\int x^j dH(x)$。在上述条件下，$\nu_n,\underline\nu_n$ 分别几乎必然弱收敛至确定紧支撑概率测度 $\nu,\underline\nu$，全部固定阶矩同时收敛，并且
$$
\begin{aligned}
m_k(\nu)&=\sum_{\pi\in\operatorname{NC}(k)}\gamma^{|\pi|-1}
\prod_{B\in\pi}h_{|B|},\\
\kappa_k(\underline\nu)&=\gamma h_k\qquad(k\ge1).
\end{aligned}
\tag{112.3}
$$

**证明。** 写 $W_n=X_nX_n^*/n$，它的边缘谱几乎必然收敛于 MP 参数 $\gamma$ 的测度。对高或宽矩形阵均可直接使用引理 105.1 关于单 Gram 的论证；由于比例极限正且有限，将高斯阵写为两个独立实高斯阵的组合，第四十二章范数估计也给出 $\|W_n\|$ 超过预设固定常数的概率可求和。因此 $\|W_n\|$ 以及 $\|S_n\|\le M\|W_n\|$ 最终具有确定紧界，全部边缘矩收敛。伴随 $\widetilde S_n$ 的范数与 $S_n$ 相同，也满足该界。

由于高斯阵左酉不变，$W_n$ 分布在酉共轭下不变。将另外的独立 Haar 酉阵引入作比较，$(\Sigma_p,W_n)$ 与 $(\Sigma_p,UW_nU^*)$ 具有同样的逐维联合律。给定 $W_n$，在范数受限事件上，定理 99.3 的二阶交替迹界为 $O(p^{-2})$，统一于给定的确定矩阵值。再加上可求和的超限概率，就可以用 Borel–Cantelli 在原联合序列上得到交替中心化迹趋零（跨尺寸不需要独立性）。由于 $p$ 与 $n$ 同阶，$p^{-2}$ 可求和。于是定理 99.4 的展开归纳给两矩阵族的自由联合矩，边缘分别为 $H$ 与 MP 参数 $\gamma$。循环迹保证 $S_n^k$ 的归一化迹与 $(W_n\Sigma_p)^k$ 的相同。

由第一百章，MP 参数 $\gamma$ 的第 $j$ 阶自由累积量是 $\gamma^{j-1}$。将乘积公式 (102.2) 应用于 $W_n$ 与 $\Sigma_p$ 的极限，
$$
m_k(\nu)=\sum_{\pi\in\operatorname{NC}(k)}
\gamma^{k-|\pi|}
\prod_{B\in K(\pi)}h_{|B|}.
$$
由于 $K$ 是不交叉分拆的双射且 $|K(\pi)|=k+1-|\pi|$，令 $\rho=K(\pi)$ 即得到 (112.3) 第一式。紧性和紧支撑上的矩唯一性给几乎必然弱极限；这与原序列是否全秩无关。再用 (112.2) 的迹关系，对 $k\ge1$ 有 $m_k(\underline\nu)=\gamma m_k(\nu)$，所以它的第 $k$ 阶矩正好为
$$
\sum_{\pi\in\operatorname{NC}(k)}
\prod_{B\in\pi}(\gamma h_{|B|}).
$$
伴随 Gram 也具有确定紧界，由矩唯一性得到唯一极限，然后读出其累积量公式。证毕。

例如 $m_1(\nu)=h_1$、$m_2(\nu)=h_2+\gamma h_1^2$，这说明样本谱方差受到总体本身变异与有限长宽比两方面的贡献。在伴随空间，方差是 $\gamma h_2$，而不是样本空间方差。这些归一化的区别对宽矩阵的零原子尤为重要。

## 112.2　从无穷远延伸到全上半平面的方程

采用柯西变换 $G_\lambda(z)=\int(z-x)^{-1}d\lambda(x)$，写 $g(z)=G_{\underline\nu}(z)$。由 (112.3)，伴随谱的 R 变换在零附近为
$$
\mathcal R_{\underline\nu}(w)
=\gamma\int\frac{x}{1-xw}\,dH(x).
$$
这个积分不是对全部复 $w$ 无条件解析，但当 $w$ 处于下半平面时分母不会在正实 $x$ 处为零。

**定理 112.2（伴随 Silverstein 方程及唯一性）。** 对任意 $z\in\mathbb C^+$，伴随柯西变换 $g(z)$ 是方程
$$
z=\frac1g+\gamma\int\frac{x}{1-xg}\,dH(x)
\tag{112.4}
$$
在 $\mathbb C^-=\{g:\operatorname{Im}g<0\}$ 中的唯一解。

**证明。** 命题 100.3 由 R 变换给出 (112.4) 在无穷远邻域的等式。对实际 $g(z)$，上半平面内虚部严格负且不为零；$H$ 紧支撑使积分关于 $z$ 局部解析（在任意固定 $z$ 的小邻域，分母绝对值在总体支撑上有严格正下界）。故等式由恒等定理延伸到整个上半平面，给出存在性。

反设存在不同的两个下半平面解 $g_1,g_2$。令 $y_i=-\operatorname{Im}g_i>0$、$\eta=\operatorname{Im}z>0$。取 (112.4) 的虚部可得
$$
\eta=\frac{y_i}{|g_i|^2}
-\gamma y_i\int\frac{x^2}{|1-xg_i|^2}\,dH(x),
$$
所以 $\gamma |g_i|^2\int x^2/|1-xg_i|^2\,dH<1$。两解方程相减并除以 $g_1-g_2$，
$$
1=\gamma g_1g_2\int\frac{x^2}{(1-xg_1)(1-xg_2)}\,dH(x).
$$
但右边绝对值由 Cauchy–Schwarz 至多为上面两条严格小于一的非负数的几何平均，严格小于一。这与等式矛盾，故下半平面解唯一。证毕。

通常 Stieltjes 变换也采用相反符号。若记 $v(z)=-g(z)=\int(x-z)^{-1}d\underline\nu(x)$，则 (112.4) 写成
$$
z=-\frac1v+\gamma\int\frac{x}{1+xv}\,dH(x),
\qquad \operatorname{Im}v>0 .
\tag{112.5}
$$
这就是下一章分析实谱支撑所用的 Silverstein 方程。反之，实际样本谱的柯西变换只需用 (112.2) 还原：
$$
G_\nu(z)=\frac{g(z)-(1-\gamma)/z}{\gamma}.
$$

## 112.3　秩亏损总体的零原子

**推论 112.3（任意总体谱的零点质量）。** 令 $q_0=H(\{0\})$，则
$$
\underline\nu(\{0\})=(1-\gamma(1-q_0))_+,\qquad
\nu(\{0\})=\max(q_0,1-1/\gamma).
\tag{112.6}
$$

**证明。** 对 $s>0$，取 $u_s=-s\,g(-s)=\int s/(s+x)\,d\underline\nu(x)>0$。由于两测度均非负支撑，$g$ 在左半平面解析，且在负轴始终严格负。因此可对 (112.4) 取 $z\to-s$ 的上侧边界极限：分母 $1-xg(-s)\ge1$，积分由在紧支撑内一致有界而连续。代入 $g(-s)=-u_s/s$ 后化简，
$$
1-u_s=\gamma\int\frac{x u_s}{s+xu_s}\,dH(x).
\tag{112.7}
$$
右边不超过 $\gamma(1-q_0)$，所以 $u_s\ge1-\gamma(1-q_0)$。若 $q=\lim_{s\downarrow0}u_s=\underline\nu(\{0\})$ 严格正，则被积函数在 $x>0$ 处趋一，在 $x=0$ 处恒零。支配收敛给 $1-q=\gamma(1-q_0)$。当 $\gamma(1-q_0)<1$，先前下界迫使 $q>0$，故恰有这个值；当 $\gamma(1-q_0)\ge1$，若 $q>0$ 会得到非正的 $q$，矛盾，所以 $q=0$。两者合并给伴随谱原子表达式。再由 (112.2) 在极限中作为测度线性关系成立，$\underline\nu(\{0\})=1-\gamma+\gamma\nu(\{0\})$，代入即得样本谱原子。证毕。

这个证明不要求 $\Sigma_p$ 在有限维精确具有某个比例的零特征值。即使它的特征值严格正、但有一部分随维数增长一起趋于零，整体极限谱的零原子仍由 (112.6) 正确描述。

## 112.4　一个精确降维的例子

设总体谱 $H=(1-r)\delta_0+r\delta_b$，其中 $0<r\le1,b>0$。这一总体可以由确定矩阵 $\Sigma_p=bP_p$（$\operatorname{rank}P_p/p\to r$）实现。由于整体样本极限只依赖 $H,\gamma$，选定该近似族不损失一般性。酉旋转将投影对角化后，高斯样本的零总体方向恒给零根，保留下来的 $\operatorname{rank}P_p$ 个方向形成普通复 Gram，长宽比趋于 $r\gamma$。于是
$$
\nu=(1-r)\delta_0+r(x\mapsto bx)_\#\mu_{r\gamma}.
$$
它的零原子为 $1-r+r(1-(r\gamma)^{-1})_+=\max(1-r,1-1/\gamma)$，和 (112.6) 一致。其正谱带显式端点为 $b(1\pm\sqrt{r\gamma})^2$。对于具有多个非零原子的总体谱，一般不能分解成各子样本 MP 的混合，因为总体不同特征子空间通过同一份样本矩阵产生耦合；但从属方程仍然提供可计算的整体谱。

## 习题

[查看本章题解](SOLUTIONS.md#第一百一十二章)

<div data-mb-exercise="ch112-ex01">

**习题 112.1。** 用 (112.3) 计算样本谱三阶矩以及伴随谱二、三阶矩，明确它们如何依赖 $h_1,h_2,h_3,\gamma$。

</div>

<div data-mb-exercise="ch112-ex02">

**习题 112.2。** 当 $H=\delta_1$ 时，将伴随方程 (112.4) 写成二次式，再用 $g=(1-\gamma)/z+\gamma G_\nu$ 推导第五章的 MP 柯西变换方程。

</div>

<div data-mb-exercise="ch112-ex03">

**习题 112.3。** 取 $H=\frac13\delta_0+\frac23\delta_2$、$\gamma=2$。求样本谱与伴随谱的零原子，并计算样本正谱带的两个端点。

</div>

<div data-mb-exercise="ch112-ex04">

**习题 112.4。** 设 $H=\frac12\delta_1+\frac12\delta_4$、$\gamma=1/2$，将 (112.5) 化为关于 $v$ 的三次方程，并指出从属根应满足的虚部符号及应排除的分母零点。

</div>

<div data-mb-exercise="ch112-ex05">

**习题 112.5。** 固定非负紧支撑总体谱 $H$，令参数 $\gamma\downarrow0$。利用矩公式证明样本极限谱弱收敛至 $H$，明确为什么要使用样本而非伴随归一化。

</div>
