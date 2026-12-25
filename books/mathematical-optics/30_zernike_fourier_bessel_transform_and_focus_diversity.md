# 第三十章　为什么一张对焦照片看不出某些像差的一阶符号

前一章在圆光瞳上把相位拆成了独立的模式。把这些模式放到焦平面的振幅里，角指数仍在，径向却会通过一次 Fourier–Bessel 积分变成另一支 Bessel 函数。更大的信息损失出现在振幅求模平方以后：一类相位会在一阶上推移强度，另一类只把振幅转向复平面的垂直方向，强度对它没有一阶响应。算清这种差别，才能理解给第二张照片故意加一点已知离焦为什么有用。

## 1　圆盘多项式的 Fourier 图有一个整洁公式

沿用[上一章](29_zernike_disk_orthogonality_and_aberration_projection.md)的 Zernike 模态和均匀面积归一。以极坐标 $(\kappa,\psi)$ 写焦平面无量纲 Fourier 变量：
$$
 \mathcal F[P](\kappa,\psi)=\frac1\pi\int_D P(r,\theta)
       e^{-i\kappa r\cos(\theta-\psi)}\,dA .
$$
本章的 $\kappa$ 已吸收物理坐标和波长之间的比例常数，与其他章节的 Fourier 自变量只差约定。开圆孔的参考振幅 $A_0(\kappa)=\mathcal F[1]=2J_1(\kappa)/\kappa$，原点按极限取一，且它是实函数。

**定理 30.1（Zernike 的 Fourier–Bessel 图）。** 对 $n=|m|+2j$、$\kappa>0$，
$$
 \mathcal F[Z_n^m](\kappa,\psi)
   =2\sqrt{n+1}\,(-i)^n e^{im\psi}\frac{J_{n+1}(\kappa)}{\kappa}. \tag{30.1}
$$
在原点按连续延拓，除常值模态外，其他模式的值均为零。

**证明。** 先积角向，Bessel 展开给
$$
 \int_0^{2\pi}e^{im\theta}e^{-i\kappa r\cos(\theta-\psi)}\,d\theta
   =2\pi(-i)^{|m|}e^{im\psi}J_{|m|}(\kappa r).
$$
负指数的写法使用 $J_{-M}=(-1)^M J_M$。令 $M=|m|$，只需证明
$$
 \int_0^1 rR_{M+2j}^M(r)J_M(\kappa r)\,dr
      =(-1)^j J_{M+2j+1}(\kappa)/\kappa.
$$
用 $t=r^2$ 与 (29.1)，左式成为
$$
 \frac1{2j!}\int_0^1
 \frac{d^j}{dt^j}\bigl[t^{M+j}(t-1)^j\bigr]\,
 t^{-M/2}J_M(\kappa\sqrt t)\,dt .
$$
对另一因子求导有
$$
 \frac d{dt}\bigl[t^{-M/2}J_M(\kappa\sqrt t)\bigr]
 =-\frac{\kappa}{2}\,t^{-(M+1)/2}J_{M+1}(\kappa\sqrt t).
$$
这是 [Bessel 递推求导式](https://dlmf.nist.gov/10.6) 的链式形式，且函数在 $t=0$ 由正则级数延拓。两端的低阶导数项消失，分部积分 $j$ 次后再令 $t=r^2$，结果为
$$
 \frac{(\kappa/2)^j}{j!}
   \int_0^1 r^{M+j+1}(r^2-1)^j J_{M+j}(\kappa r)\,dr .
$$
为计算最后的积分，令 $L_j^\nu=\int_0^1 r^{\nu+1}(1-r^2)^j J_\nu(\kappa r)\,dr$。由 $\frac{d}{dr}[r^{\nu+1}J_{\nu+1}(\kappa r)]=\kappa r^{\nu+1}J_\nu(\kappa r)$，得 $L_0^\nu=J_{\nu+1}(\kappa)/\kappa$，且 $L_j^\nu=(2j/\kappa)L_{j-1}^{\nu+1}$（$j>0$）。迭代后，前因子抵消，只剩 $(-1)^j J_{M+2j+1}/\kappa$。合并角积分与归一系数，并用 $(-i)^M(-1)^j=(-i)^n$，即得 (30.1)。原点值由低阶 Bessel 级数或正交性得到。$\square$

因此同一总次数的模式在焦平面有同一种径向 Bessel 因子，不同的角指数仍能区别方向。它没有说两个模式产生的**强度平方**也可以简单叠加。

## 2　相位的中心反射奇偶性，在强度的一阶上很重要

对实相位 $\varphi$，令入瞳为 $P_\varepsilon=e^{i\varepsilon\varphi}$。其图样为 $I_\varepsilon=|\mathcal F[P_\varepsilon]|^2$。

**命题 30.2（单张对焦强度的一阶盲区）。** 在均匀圆瞳，$I_\varepsilon$ 在零相位处的一阶变分为
$$
 \left.\partial_\varepsilon I_\varepsilon\right|_0
    =-2 A_0(\kappa)\,\operatorname{Im}\mathcal F[\varphi](\kappa,\psi). \tag{30.2}
$$
它只依赖 $\varphi$ 对中心反射 $\boldsymbol x\mapsto-\boldsymbol x$ 的奇部分。若已知整个焦平面的连续强度，则该一阶变分全零当且仅当相位为中心偶函数（按几乎处处计）。

**证明。** 用 $e^{i\varepsilon\varphi}=1+i\varepsilon\varphi+O(\varepsilon^2\varphi^2)$，对 $\varphi\in L^2$ 可以将积分余量用 $\|\varphi\|_D^2$ 一致控制。$A_0$ 实，所以平方模的一阶项即 $2\operatorname{Re}[A_0 i\mathcal F\varphi]$，是 (30.2)。实偶相位的 Fourier 变换为实，实奇相位的变换为纯虚，得到第一结论。反过来，若所有位置的变分都为零，$A_0$ 非零的稠密点上，奇部分的 Fourier 变换必为零；由连续性它处处为零，再由 Fourier 变换的唯一性，奇部分为零。这里用 $A_0$ 的零点是孤立零半径，不把在一条暗环上未见变化当作全局盲区。$\square$

由 $n$ 与 $m$ 同奇偶，(30.1) 也直接显示偶次数实模态的一阶不可见性。更强一点，若 $\varphi$ 中心偶，则 $I_\varepsilon=I_{-\varepsilon}$ **精确成立**：用共轭换符号使 Fourier 振幅变成其在 $-\boldsymbol\kappa$ 处的共轭，再用中心对称消去负号。这是给定圆瞳模型里的一个精确歧义；不是声称所有偶相位都不会改变图像，二阶和更高阶影响仍可出现。

## 3　加一份已知离焦，可以让一项偶模式露出来

令 $d$ 为已知的中心偶偏置相位，$b$ 为其小幅度；未知的另一个中心偶相位依旧记为 $\varepsilon\varphi$。假定这两个相位有界（例如来自有限 Zernike 展开）。记实函数
$$
 D=\mathcal F[d],\qquad F=\mathcal F[\varphi],\qquad
 L=\mathcal F[d\varphi].
$$
对第二张图 $I_{b,\varepsilon}=|\mathcal F(e^{ibd+i\varepsilon\varphi})|^2$，在 $\varepsilon=0$ 做一阶变化，再对 $b$ 展开，
$$
 \left.\partial_\varepsilon I_{b,\varepsilon}\right|_0
   =2b\,[D F-A_0 L]+O(b^2). \tag{30.3}
$$
确实，基准振幅是 $A_0+ibD+O(b^2)$，关于未知相位的导数是 $iF-bL+O(b^2)$；在前一个量取共轭，乘第二个量并取二倍实部，即有 (30.3)。若 $d$ 取均值为零的离焦，焦心满足 $D(0)=0,A_0(0)=1$，故导数首项是 $-2b\,\langle d,\varphi\rangle_D$。于是一个本来在焦心的一阶盲区内的离焦分量，在偏焦图上可以变成有符号的强度斜率。这一条读出的是一个方向的投影，不宣称一张额外偏焦图就能唯一恢复所有相位或消掉常值相位。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　用积分递推复算一个低阶模式。** 对 $R_2^0=2r^2-1$，求 $\int_0^1 r(2r^2-1)J_0(\kappa r)dr$，与 (30.1) 的符号比较。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　何种中心相位能精确反号而不改图。** 对实中心偶 $\varphi$，证明 $\mathcal F[e^{-i\varphi}]=\overline{\mathcal F[e^{i\varphi}]}$，并解释为什么对一般不具中心偶性的相位不能直接删掉 $\boldsymbol\kappa\mapsto-\boldsymbol\kappa$。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　倾斜不是焦平面模糊。** 对相位 $\varphi(\boldsymbol x)=\boldsymbol b\cdot\boldsymbol x$，直接求焦振幅，说明强度图如何改变。与奇相位的一阶强度结论比较。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　偏焦也读不出常值相位。** 令 $\varphi$ 为常数，从精确的入瞳和 (30.3) 两种角度分别证明任何已知偏置都不会使它在强度中可见。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　给定同形离焦时的焦心斜率。** 取 $d=\varphi=\sqrt3(2r^2-1)$。用 $t=r^2$ 对焦心振幅直接积分，求 $I_{b,\varepsilon}(0)$，并核对对 $\varepsilon$ 求导后的首项 $-2b$。

</div>

[查看习题解答](SOLUTIONS.md#第三十章)
