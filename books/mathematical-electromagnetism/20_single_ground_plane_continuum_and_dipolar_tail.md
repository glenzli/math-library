# 第二十章　一侧接地之后，为什么远处的电势变成偶极尾

同一张面内可极化的介电片，若在一侧加上接地平面，远处不再看到上一章的库仑单极尾。没有片极化时可以放一个异号镜像立即算出这个变化；有片极化时，上下两侧通量和片内极化共同选择不同的波数，不一定还有一个简单镜像。本章先算电势的 Fourier 乘子，再把它分解成正的衰减核。这样远处虽是幂律，也能精确读出它由哪些横向尺度组成，以及首项为什么不依赖面极化率。

## 20.1　地面关闭了一侧，另一侧仍有半空间

令片在 $z=0$，上半空间 $z>0$ 的介电率为 $\varepsilon_+>0$，片下 $-d<z<0$ 的介电率为 $\varepsilon_->0$，$z=-d$ 为理想零势接地面；$\chi_s>0$ 为面极化率。沿用 (18.1) 的二维 Fourier 约定。以单位自由点电荷为源，记片上势核为 $G(r)$。对单位片面振幅，顶侧的模式是 $e^{-kz}$，底侧的是 $\sinh(k(z+d))/\sinh(kd)$，于是两侧的总位移通量和面极化给
$$
\widehat G(k)=\frac{1}
 {\chi_s k^2+\varepsilon_+k+\varepsilon_-k\coth(kd)},\qquad k=|\xi|>0 .
\tag{20.1}
$$
$\varepsilon_-k\coth(kd)\to\varepsilon_-/d$ 当 $k\downarrow0$；这项平板电容消掉了零波数的单极奇性。但上侧的 $\varepsilon_+ k$ 仍不解析于 $k^2=0$，因此不能由零波数有限直接断言横向是指数屏蔽。单边接地下的偶极物理亦可对照 [邻近屏蔽的原始研究](https://doi.org/10.1038/s41467-020-15829-1)。这里保持的是纯静电线性面极化模型，不使用二维电子气的自由载流子响应。

## 20.2　把无穷多个波数写成正谱的投影

**命题 20.1（单接地面的谱响应）。** 定义 $\mathfrak m(\zeta)=\widehat G(\sqrt\zeta)$，在 $\mathbb C\setminus(-\infty,0]$ 用 $\operatorname{Re}\sqrt\zeta>0$ 的支。它有 Stieltjes 表示
$$
\mathfrak m(\zeta)=\int_0^\infty\frac{\rho(\ell)}{\ell+\zeta}\,d\ell,\qquad
\rho(\ell)=\frac{\varepsilon_+\sqrt\ell}
 {\pi\left[(\varepsilon_-\sqrt\ell\cot(d\sqrt\ell)-\chi_s\ell)^2+
                       \varepsilon_+^2\ell\right]} ,
\tag{20.2}
$$
且谱质量 $\int_0^\infty \rho(\ell)\,d\ell=1/\chi_s$。

**证明。** 用纵向的 Hilbert 空间 $\mathcal H=L^2((-d,\infty),\varepsilon(z)\,dz)\oplus\mathbb C$，第二分量的内积权重取 $\chi_s$，并在型域中令第二分量等于 $u(0)$，其中 $u\in H^1((-d,\infty))$、$u(-d)=0$。非负能量型是 $\int\varepsilon|u'|^2dz$。型闭合来自 $H^1$ 完备及其迹连续；它稠密，因为可先用避开界面的光滑函数近似第一分量，再以界面附近越来越窄的连续峰修正第二分量而让额外 $L^2$ 范数趋零。用闭非负型的表示定理（外部输入）得到自伴算子 $A$。向量 $e=(0,\chi_s^{-1})$ 表示对片面值的单位加载。对 $\zeta>0$ 解 $(A+\zeta)u=e$ 的弱方程，用两侧的纵向模式和片面跃迁，得到 $\mathfrak m(\zeta)=\langle(A+\zeta)^{-1}e,e\rangle$；这也解释了 (20.1) 的 $\chi_s k^2$ 项。谱定理给正的 Stieltjes 谱测度，质量是 $\|e\|^2=1/\chi_s$。

用 Stieltjes 反演（外部输入），在 $\zeta=-\ell+\mathrm i0$ 上取 $\sqrt\zeta=\mathrm i\sqrt\ell$，则 $\sqrt\zeta\coth(d\sqrt\zeta)=\sqrt\ell\cot(d\sqrt\ell)$，取 $-\operatorname{Im}\mathfrak m/\pi$ 便得到 (20.2)。在远离 $\cot$ 的离散极点与零的闭子区间，分母的虚部严格正，边界值连续且局部一致有界，反演得该区间完全由这个密度给出。在 $\cot$ 的极点，$\mathfrak m$ 反而趋于零；在 $\ell=0$ 也有有限极限 $d/\varepsilon_-$，这些例外点均无原子。由于余下的例外集合可数，不可能还藏有非原子的额外测度。证毕。

## 20.3　低谱变量决定精确的远距离尾部

对 (20.2) 作二维逆变换。$(k^2+\ell)^{-1}$ 的径向核是 $K_0(r\sqrt\ell)/(2\pi)$：先写成 $\int_0^\infty e^{-t(k^2+\ell)}dt$，将二维 Gaussian 逆变换为 $(4\pi t)^{-1}e^{-r^2/(4t)}$，再对 $t$ 积分即可。这是 [NIST DLMF §10.32 的 $K_0$ 表示](https://dlmf.nist.gov/10.32.E10) 的同一归一化。热核正、测度正，换序可先在分布意义下作，再在 $r>0$ 处得到
$$
G(r)=\frac{1}{2\pi}\int_0^\infty K_0(r\sqrt\ell)\rho(\ell)\,d\ell .
\tag{20.3}
$$
低端 $\rho=O(\sqrt\ell)$，足以积掉 $K_0$ 的对数奇性；上端用总谱质量和 $K_0$ 随正参数递减。

**定理 20.1（单接地面的偶极型片上尾部）。** 固定材料与 $d>0$，令 $a=\varepsilon_-/d$，则
$$
G(r)=\frac{\varepsilon_+}{2\pi a^2 r^3}+O(r^{-5}),\qquad r\to\infty.
\tag{20.4}
$$

**证明。** $\sqrt\ell\cot(d\sqrt\ell)=1/d-d\ell/3+O(\ell^2)$，所以 $\rho(\ell)=\varepsilon_+\sqrt\ell/(\pi a^2)+O(\ell^{3/2})$。大于某个固定低谱阈值的贡献由 (20.3) 中 $K_0$ 的指数尾和总谱质量控制。对低谱贡献，令 $u=r\sqrt\ell$；主项是 $\varepsilon_+/(\pi^2 a^2r^3)$ 乘 $\int_0^\infty u^2 K_0(u)du=\pi/2$，把低谱项积分上限延到无穷只引入指数小误差。剩余的 $\ell^{3/2}$ 经同一换元是 $O(r^{-5})$，因 $\int_0^\infty u^4K_0(u)du<\infty$。两个矩由 $K_0(u)=\int_0^\infty e^{-u\cosh t}dt$ 后直接积分或查 [NIST DLMF §10.43](https://dlmf.nist.gov/10.43.E19)。证毕。

若两侧同介质 $\varepsilon_+=\varepsilon_-=\varepsilon$，首阶系数化为 $d^2/(2\pi\varepsilon)$。面极化率只进入更次的 $\ell$ 系数，故不会改这个首阶。近处也可用 (20.3) 看出对数系数仍是 $1/(2\pi\chi_s)$：对每个固定 $\ell>0$，$K_0(r\sqrt\ell)/\log(1/r)\to1$，在小 $\ell$ 一段用 $1+|\log\ell|$ 作支配并结合密度，在其余部分用 $K_0$ 单调性和有限谱质量。接地面改变的是低谱尾而不是最高波数的片极化项。

## 习题

[查看本章题解](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**练习 20.1（无片极化时的镜像核对）。** 两侧同介质、$\chi_s=0$。从 (20.1) 还原一个异号镜像的实空间片上势，并求其大 $r$ 主项。为何本练习仍可使用 (20.1)，但不能从有限谱质量 $1/\chi_s$ 开始？

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2（谱权重为什么是有限数）。** 写出型域中以界面值作单位测试的向量 $e$，核对其范数和谱质量。再用 (20.1) 的高波数极限独立验证这一总质量。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3（只改上侧介质与只改下侧介质）。** 固定 $d$ 和 $\chi_s$。若把上侧介电率乘二、下侧乘三，片上远处首项的系数变为原先几倍？给出对应的低谱解释。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4（从 $K_0$ 的定义直接算两个矩）。** 使用 $K_0(u)=\int_0^\infty e^{-u\cosh t}dt$，分别求 $\int_0^\infty u^2K_0(u)du$ 与 $\int_0^\infty u^4K_0(u)du$。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5（第一次出现面极化率的远处修正）。** 展开 (20.2) 的小 $\ell$ 密度至 $\ell^{3/2}$，求 (20.4) 里的 $r^{-5}$ 项。令两侧同介质再取 $\chi_s\downarrow0$，与单镜像的展开核对。

</div>
