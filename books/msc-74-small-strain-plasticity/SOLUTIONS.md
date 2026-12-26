# 习题解答

## 第一章　一维理想弹塑性

<div data-mb-solution="solution-uniaxial-perfect-yield-threshold" data-mb-for="uniaxial-perfect-yield-threshold">

**练习 1.1 解答。** 初始 $p=0$，屈服应变为 $Y/E=0.001$。依次用定理 1.1 截断试应力，并由 $p=\varepsilon-\sigma/E$ 回算塑性应变，得到

| 总应变 $\varepsilon$ | 试应力（$\mathrm{MPa}$） | 应力（$\mathrm{MPa}$） | 塑性应变 $p$ |
| --- | --- | --- | --- |
| $0.0005$ | $100$ | $100$ | $0$ |
| $0.001$ | $200$ | $200$ | $0$ |
| $0.0015$ | $300$ | $200$ | $0.0005$ |

中间一步恰到屈服应力，仍保留旧的塑性应变。最后一步的试应力超过屈服应力，才出现正塑性增量。

</div>

<div data-mb-solution="solution-uniaxial-perfect-reverse-yield" data-mb-for="uniaxial-perfect-reverse-yield">

**练习 1.2 解答。** 峰值应变 $0.0025$ 大于屈服应变 $0.001$，故 $\sigma=100\,\mathrm{MPa}$、$p=0.0025-0.001=0.0015$。反向减小应变时，初期保持 $p=0.0015$，应力为 $E(\varepsilon-0.0015)$，所以在 $\varepsilon=0.0015$ 时第一次为零。

压缩屈服要求 $E(\varepsilon-0.0015)=-100\,\mathrm{MPa}$，即 $\varepsilon=0.0005$。继续到 $\varepsilon=0$ 时，应力保持在压缩屈服应力 $-100\,\mathrm{MPa}$，由 $p=0-(-100)/100\,000$ 得终点 $p=0.001$。因此这次回程既有弹性段，也有反向塑性段。

</div>

<div data-mb-solution="solution-uniaxial-perfect-monotone-refinement" data-mb-for="uniaxial-perfect-monotone-refinement">

**练习 1.3 解答。** 初态应力为 $100\,000(0.0001-0.0004)\,\mathrm{MPa}=-30\,\mathrm{MPa}$，处于容许区间。逐步计算，

| 总应变 $\varepsilon$ | 试应力（$\mathrm{MPa}$） | 应力（$\mathrm{MPa}$） | 塑性应变 $p$ |
| --- | --- | --- | --- |
| $0.0007$ | $30$ | $30$ | $0.0004$ |
| $0.0014$ | $100$ | $100$ | $0.0004$ |
| $0.0020$ | $160$ | $100$ | $0.0010$ |

直接从初态更新到 $\varepsilon=0.0020$ 时，试应力也是 $100\,000(0.0020-0.0004)\,\mathrm{MPa}=160\,\mathrm{MPa}$，得到同一个终点。这一段应变单调增加，可以把各个弹性预测的应力增量合并后再限制上端点。

</div>

<div data-mb-solution="solution-uniaxial-perfect-unloading-work" data-mb-for="uniaxial-perfect-unloading-work">

**练习 1.4 解答。** 屈服应变为 $160/80\,000=0.002$。峰值时 $\sigma=160\,\mathrm{MPa}$，塑性应变为 $0.0035-0.002=0.0015$。加载中的应力–应变图由一段三角形和一段矩形构成，所以单位参考体积的加载功为

$$
\tfrac12(160)(0.002)+(160)(0.0015)
=0.40\,\mathrm{MPa}.
$$

卸至应力为零时，弹性应变从 $0.002$ 降到零，$p$ 保持 $0.0015$。可回收的能量为 $\frac12(160)(0.002)=0.16\,\mathrm{MPa}$。整个历程的塑性应变总变差为 $0.0015$，所以塑性耗散为 $Y(0.0015)=0.24\,\mathrm{MPa}$，恰等于加载功减去回收能量。

</div>

<div data-mb-solution="solution-uniaxial-perfect-history-counterexample" data-mb-for="uniaxial-perfect-history-counterexample">

**练习 1.5 解答。** 正向加载到 $1.8\varepsilon_y$ 时，$\sigma=Y$、$p=0.8\varepsilon_y$。保持这个 $p$ 回到 $\varepsilon=0$ 时，试应力为 $-0.8Y$。回程中的应力从 $Y$ 单调降到 $-0.8Y$，一直在容许区间，故 $p$ 确实保持不变。

负向加载到 $-1.8\varepsilon_y$ 时，$\sigma=-Y$、$p=-0.8\varepsilon_y$。保持 $p$ 回到零总应变，应力从 $-Y$ 单调升到 $0.8Y$，也没有越界。因此两次的最后总应变都是零，塑性应变分别为 $0.8\varepsilon_y$ 与 $-0.8\varepsilon_y$，最终应力分别为 $-0.8Y$ 与 $0.8Y$，两个回程均未发生反向塑性流动。

</div>

## 第二章　线性各向同性硬化

<div data-mb-solution="solution-isotropic-hardening-first-correction" data-mb-for="isotropic-hardening-first-correction">

**练习 2.1 解答。** 试应力为 $200\,000(0.002)\,\mathrm{MPa}=400\,\mathrm{MPa}$，旧屈服半宽为 $200\,\mathrm{MPa}$。定理 2.1 给

$$
\Delta\gamma=\frac{400-200}{200\,000+50\,000}=0.0008.
$$

试应力为正，故 $p=\alpha=0.0008$。修正应力为 $400-200\,000(0.0008)=240\,\mathrm{MPa}$。新屈服半宽为 $200+50\,000(0.0008)=240\,\mathrm{MPa}$，和修正后的应力大小一致。

</div>

<div data-mb-solution="solution-isotropic-hardening-reversal" data-mb-for="isotropic-hardening-reversal">

**练习 2.2 解答。** 试应力是 $100\,000(-0.001-0.0008)\,\mathrm{MPa}=-180\,\mathrm{MPa}$，旧屈服半宽为 $100+25\,000(0.0008)=120\,\mathrm{MPa}$。于是

$$
\Delta\gamma=\frac{180-120}{125\,000}=0.00048.
$$

负试应力决定 $p-p_-=-0.00048$，故 $p=0.00032$。累积变量相加的是变化绝对值，故 $\alpha=0.00128$，新屈服半宽为 $132\,\mathrm{MPa}$。应力为 $-180+100\,000(0.00048)=-132\,\mathrm{MPa}$。反向压缩降低了有符号的 $p$，同时增大了 $\alpha$。

</div>

<div data-mb-solution="solution-isotropic-hardening-compare-perfect" data-mb-for="isotropic-hardening-compare-perfect">

**练习 2.3 解答。** 两个模型的初始屈服应变均为 $0.001$，试应力均为 $250\,\mathrm{MPa}$。理想模型将应力修正为 $100\,\mathrm{MPa}$，所以 $p=0.0025-0.001=0.0015$。屈服后的应力恒定，切线模量为零。

硬化模型给出的塑性应变是 $(250-100)/(100\,000+50\,000)=0.001$，实际应力为 $100\,000(0.0025-0.001)=150\,\mathrm{MPa}$。屈服后的切线模量为

$$
\frac{EH}{E+H}=\frac{100\,000}{3}\,\mathrm{MPa}.
$$

同一终点总应变下，硬化模型的应力更高，塑性应变较小。

</div>

<div data-mb-solution="solution-isotropic-hardening-energy-accounting" data-mb-for="isotropic-hardening-energy-accounting">

**练习 2.4 解答。** 加载至 $\varepsilon_y=0.001$ 的三角形面积为 $\tfrac12(100)(0.001)=0.05\,\mathrm{MPa}$。塑性段应力从 $100$ 线性增到 $120\,\mathrm{MPa}$，应变再增加 $0.001$，故梯形面积为 $\tfrac12(100+120)(0.001)=0.11\,\mathrm{MPa}$。加载功合计 $0.16\,\mathrm{MPa}$。

峰值状态 $p=\alpha=0.0008$，弹性应变为 $0.0012$，故弹性储能为 $(100\,000/2)(0.0012)^2=0.072\,\mathrm{MPa}$。硬化储能为 $(25\,000/2)(0.0008)^2=0.008\,\mathrm{MPa}$，耗散为 $Y_0(0.0008)=0.08\,\mathrm{MPa}$。三项之和为 $0.16\,\mathrm{MPa}$，与加载功相同。

</div>

<div data-mb-solution="solution-isotropic-hardening-identify-modulus" data-mb-for="isotropic-hardening-identify-modulus">

**练习 2.5 解答。** 塑性段斜率满足 $M=EH/(E+H)$。移项得 $ME=(E-M)H$。既然 $M<E$，可解出

$$
H=\frac{EM}{E-M}.
$$

代入数据，$H=120\,000\cdot30\,000/(120\,000-30\,000)\,\mathrm{MPa}=40\,000\,\mathrm{MPa}$。对于任意有限 $H\ge0$，$H/(E+H)<1$，所以 $M<E$。$M=E$ 只能是 $H$ 趋于无穷大时的极限。$M=0$ 对应 $H=0$。

</div>

## 第三章　偏应力与径向返回

<div data-mb-solution="solution-radial-return-pure-shear-yield" data-mb-for="radial-return-pure-shear-yield">

**练习 3.1 解答。** 应力迹为 $3m$，因此去掉体积部分 $m\mathbf I$ 后，偏应力只在 $(1,2),(2,1)$ 两项取 $\tau$。 Frobenius 范数为 $\sqrt{\tau^2+\tau^2}=\sqrt2|\tau|$。除以 $b=\sqrt{2/3}$ 得 $\sigma_{\rm eq}=\sqrt3|\tau|$。因屈服条件为 $\sigma_{\rm eq}\le Y$，可接受的区间为 $-Y/\sqrt3\le\tau\le Y/\sqrt3$。参数 $m$ 只进入体积应力，改变它不影响这个区间。

</div>

<div data-mb-solution="solution-radial-return-elastic-with-volume" data-mb-for="radial-return-elastic-with-volume">

**练习 3.2 解答。** 总应变迹为 $0.0003$，给出体积应力 $21\mathbf I\,\mathrm{MPa}$。总偏应变为 $0.0014\boldsymbol A$，减去旧塑性应变得到 $0.0010\boldsymbol A$，故试偏应力为 $60\boldsymbol A\,\mathrm{MPa}$。由于 $\|\boldsymbol A\|=1$，试等效应力是 $60/b=30\sqrt6\,\mathrm{MPa}<90\,\mathrm{MPa}$。此步保持弹性，$\Delta\alpha=0$，实际应力就是 $(21\mathbf I+60\boldsymbol A)\,\mathrm{MPa}$，塑性应变仍为 $0.0004\boldsymbol A$。

</div>

<div data-mb-solution="solution-radial-return-hardening-direction" data-mb-for="radial-return-hardening-direction">

**练习 3.3 解答。** $\boldsymbol B$ 无迹，Frobenius 范数为一。总应变无迹，故无体积应力。减去旧塑性应变后，试弹性偏应变为 $0.003b\boldsymbol B$。乘以 $2G$ 得 $\boldsymbol s^{\rm tr}=300b\boldsymbol B\,\mathrm{MPa}$，试等效应力为 $300\,\mathrm{MPa}$。旧屈服应力为 $100+50\,000(0.001)=150\,\mathrm{MPa}$，故定理 3.1 给出

$$
\Delta\alpha=\frac{300-150}{3\cdot50\,000+50\,000}=0.00075.
$$

更新后的 $\alpha$ 为 $0.00175$，屈服应力为 $187.5\,\mathrm{MPa}$。塑性应变增量为 $(0.00075/b)\boldsymbol B$，沿 $\boldsymbol B$ 方向。修正偏应力也是同一方向，其等效值 $300-150\,000(0.00075)=187.5\,\mathrm{MPa}$ 校核了新屈服条件。

</div>

<div data-mb-solution="solution-radial-return-not-componentwise" data-mb-for="radial-return-not-componentwise">

**练习 3.4 解答。** 因 $\boldsymbol A,\boldsymbol B$ 正交且范数各为一，试偏应力范数是 $\sqrt2\,\rho_0$。它在这两个方向上的系数已都等于 $\rho_0$，按分量限制在题设区间会把应力原样保留，仍然超出屈服球。定理 3.1 的理想分支将试偏应力整体乘以 $\rho_0/(\sqrt2\,\rho_0)=1/\sqrt2$，结果为

$$
\boldsymbol s=\frac{\rho_0}{\sqrt2}(\boldsymbol A+\boldsymbol B).
$$

它与试偏应力同向，且范数恰为 $\rho_0$。

</div>

<div data-mb-solution="solution-radial-return-volume-invariance" data-mb-for="radial-return-volume-invariance">

**练习 3.5 解答。** $\operatorname{dev}(\eta\mathbf I)=\boldsymbol 0$，所以总偏应变、试偏应力和试等效应力都未改变。定理 3.1 于是给出相同的等效塑性增量、塑性应变、累积塑性应变与修正偏应力。

令 $u=\operatorname{tr}\boldsymbol\varepsilon$。加项后总应变迹为 $u+3\eta$，所以总应力的变化来自体积部分，等于 $3K\eta\mathbf I$。体积储能之差为

$$
\frac K2\left((u+3\eta)^2-u^2\right)=3K\eta u+\frac{9K}{2}\eta^2.
$$

这次改变只涉及体积反应，原来的畸变储能与塑性更新同时保留。

</div>
