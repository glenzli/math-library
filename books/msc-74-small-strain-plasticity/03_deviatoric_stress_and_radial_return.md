# 第三章　多轴加载时，应力怎样返回屈服面

一小块固体可以在三个方向上均匀扩张，也可以在体积变化很小的同时发生形状改变。两种应变都能产生应力。在 von Mises 模型中，屈服由改变形状的那部分应力判断。多轴加载时，试应力既有大小也有方向，需要找出哪些分量参加塑性校正，以及硬化如何改变应力应当返回的位置。

## 3.1　体积变化、畸变能和等效应力

总小应变为 $\boldsymbol\varepsilon\in\operatorname{Sym}(3)$，其中 $\operatorname{Sym}(3)$ 是实对称 $3\times3$ 矩阵的空间。用 $\mathbf I$ 记单位矩阵，用 $A:B=\sum_{i,j}A_{ij}B_{ij}$ 表示 Frobenius 内积，令 $\|A\|^2=A:A$。任一应变可写成

$$
\boldsymbol\varepsilon
=\frac{\operatorname{tr}\boldsymbol\varepsilon}{3}\mathbf I+\boldsymbol e,
\qquad
\boldsymbol e=\boldsymbol\varepsilon-\frac{\operatorname{tr}\boldsymbol\varepsilon}{3}\mathbf I.
$$

因 $\operatorname{tr}\mathbf I=3$，$\operatorname{tr}\boldsymbol e=0$。它与单位矩阵的内积也为零，因此与体积部分正交。取塑性应变 $\boldsymbol P$ 为对称无迹矩阵，这是塑性应变无体积变化的模型条件。设体积模量 $K>0$、剪切模量 $G>0$，均为应力单位，则每单位参考体积的弹性储能为

$$
\psi_{\rm el}=\frac K2(\operatorname{tr}\boldsymbol\varepsilon)^2+G\|\boldsymbol e-\boldsymbol P\|^2.
$$

固定 $\boldsymbol P$，在方向 $\boldsymbol Z$ 上求导。第一项的导数是 $K(\operatorname{tr}\boldsymbol\varepsilon)\operatorname{tr}\boldsymbol Z$。第二项给 $2G(\boldsymbol e-\boldsymbol P):\operatorname{dev}\boldsymbol Z$，其中 $\operatorname{dev}\boldsymbol Z=\boldsymbol Z-(\operatorname{tr}\boldsymbol Z)\mathbf I/3$。因 $\boldsymbol e-\boldsymbol P$ 无迹，第二个内积可以直接使用 $\boldsymbol Z$。由应力与应变变化的功配对得到

$$
\boldsymbol\sigma=K(\operatorname{tr}\boldsymbol\varepsilon)\mathbf I+\boldsymbol s,\qquad
\boldsymbol s=2G(\boldsymbol e-\boldsymbol P).
$$

其中 $\boldsymbol s$ 是偏应力，弹性畸变能可以写成 $\|\boldsymbol s\|^2/(4G)$。令 $b=\sqrt{2/3}$。定义 von Mises 等效应力为 $\sigma_{\rm eq}=\|\boldsymbol s\|/b$。选择因子 $b$ 可以与一维的屈服应力比较。若总应力为 $\operatorname{diag}(\tau,0,0)$，偏应力是 $\operatorname{diag}(2\tau/3,-\tau/3,-\tau/3)$，范数为 $b|\tau|$，于是 $\sigma_{\rm eq}=|\tau|$。

## 3.2　固定屈服半径时，回映沿哪个方向

在理想塑性中，给定屈服应力 $Y_0>0$，容许的偏应力满足 $\|\boldsymbol s\|\le \rho_0$，其中 $\rho_0=bY_0$。这是对称无迹矩阵空间内的闭球。球的表面法向沿 $\boldsymbol s$ 的方向。关联流动要求，若塑性应变增量 $\Delta\boldsymbol P\ne0$，则末端应力位于球面上，且 $\Delta\boldsymbol P$ 沿该处的外法向。

对给定总应变 $\boldsymbol\varepsilon$ 和旧塑性应变 $\boldsymbol P_-$，弹性试应力的偏量是 $\boldsymbol s^{\rm tr}=2G(\boldsymbol e-\boldsymbol P_-)$。理想模型在无迹空间最小化

$$
G\|\boldsymbol e-\boldsymbol Q\|^2+\rho_0\|\boldsymbol Q-\boldsymbol P_-\|.
$$

取 $\Delta\boldsymbol P=\boldsymbol Q-\boldsymbol P_-$。把目标展开，删去常数后，得到 $G\|\Delta\boldsymbol P\|^2-\boldsymbol s^{\rm tr}:\Delta\boldsymbol P+\rho_0\|\Delta\boldsymbol P\|$。对固定的长度，内积在 $\Delta\boldsymbol P$ 沿试偏应力的方向时最大，且这个方向在同一无迹空间内。由此只需沿该方向确定塑性增量的大小。带硬化时也使用这个方向计算，但新的球半径需要与累积塑性应变同时确定。

## 3.3　带各向同性硬化的径向返回

定义等效累积塑性应变 $\alpha\ge0$，使每步的增量为 $\Delta\alpha=b\|\Delta\boldsymbol P\|$。采用线性各向同性硬化，令 $Y(\alpha)=Y_0+H\alpha$，其中 $H\ge0$。这样偏应力球的半径为 $bY(\alpha)$。若本步发生关联塑性流动，末端应力与本步塑性应变增量的配对为

$$
\boldsymbol s:\Delta\boldsymbol P=bY(\alpha)\|\Delta\boldsymbol P\|=Y(\alpha)\Delta\alpha.
$$

这说明等效应变的尺度与等效屈服应力一致。沿用第二章的硬化储能 $H\alpha^2/2$ 和耗散率系数 $Y_0$。固定本步总应变，在 $\boldsymbol Q\in\operatorname{Sym}(3)$、$\operatorname{tr}\boldsymbol Q=0$ 且 $\eta\ge\alpha_-+b\|\boldsymbol Q-\boldsymbol P_-\|$ 上，最小化

$$
G\|\boldsymbol e-\boldsymbol Q\|^2+\frac H2\eta^2+Y_0(\eta-\alpha_-).
$$

体积储能只取决于已给定的总应变，在此最小化问题中为常数。

**定理 3.1（材料点的三维径向校正）** 设 $K,G,Y_0>0$、$H\ge0$，旧塑性应变对称且无迹，$\alpha_-\ge0$。记 $q^{\rm tr}=\|\boldsymbol s^{\rm tr}\|/b$、$Y_-=Y_0+H\alpha_-$。上述问题有唯一最小点，且

$$
\Delta\alpha=\frac{\max(q^{\rm tr}-Y_-,0)}{3G+H}.
$$

当 $\Delta\alpha=0$ 时，$\boldsymbol P=\boldsymbol P_-$、$\alpha=\alpha_-$、$\boldsymbol s=\boldsymbol s^{\rm tr}$。当 $\Delta\alpha>0$ 时，

$$
\begin{aligned}
\Delta\boldsymbol P&=\frac{\Delta\alpha}{b}\frac{\boldsymbol s^{\rm tr}}{\|\boldsymbol s^{\rm tr}\|},&
\boldsymbol P&=\boldsymbol P_-+\Delta\boldsymbol P,\\
\alpha&=\alpha_-+\Delta\alpha,&
\boldsymbol s&=\boldsymbol s^{\rm tr}-2G\Delta\boldsymbol P.
\end{aligned}
$$

体积应力仍为 $K(\operatorname{tr}\boldsymbol\varepsilon)\mathbf I$。塑性分支的更新偏应力落在新球面上，并与试偏应力同向。当 $H=0$ 时，可直接写成 $\boldsymbol s=(\rho_0/\|\boldsymbol s^{\rm tr}\|)\boldsymbol s^{\rm tr}$。

**证明。** 对任意给定的 $\boldsymbol Q$，目标随可行的 $\eta$ 严格增大，因为 $H\eta+Y_0>0$。令 $\delta=\boldsymbol Q-\boldsymbol P_-$、$t=\|\delta\|$，代入最小可行值 $\eta=\alpha_-+bt$。删去常数后目标为

$$
\left(G+\frac{Hb^2}{2}\right)t^2-\boldsymbol s^{\rm tr}:\delta+bY_-t.
$$

由内积不等式，对给定 $t$，该表达式的最小值是

$$
\left(G+\frac{Hb^2}{2}\right)t^2-\bigl(\|\boldsymbol s^{\rm tr}\|-bY_-\bigr)t.
$$

当 $\boldsymbol s^{\rm tr}\ne0$ 且 $t>0$，唯一取得这一值的方向为 $\delta=t\,\boldsymbol s^{\rm tr}/\|\boldsymbol s^{\rm tr}\|$。若 $t=0$，$\delta$ 必为零。最小化这个 $t\ge0$ 的严格凸二次式，得到

$$
t=\frac{\max(\|\boldsymbol s^{\rm tr}\|-bY_-,0)}{2G+Hb^2}.
$$

若试偏应力为零，则只能取 $t=0$，无需构造单位方向。由 $\Delta\alpha=bt$ 和 $b^2=2/3$，所述 $\Delta\alpha$ 公式成立。$t$ 唯一，且正长度时方向也唯一，故原增量问题的解唯一。

在塑性分支，校正后的偏应力沿试偏应力方向的大小为 $\|\boldsymbol s^{\rm tr}\|-2Gt$。除以 $b$，可写成 $q^{\rm tr}-3G\Delta\alpha=Y_-+H\Delta\alpha$。右端为正且等于更新的屈服应力，故偏应力保持方向并落到新球面。塑性应变增量也同向，满足相应球面的关联流动。$H=0$ 时该球面固定在 $\rho_0$，于是偏应力回到原球面。

## 3.4　一组同时有体积应变和偏应变的试算

取无迹单位方向 $\boldsymbol A=\operatorname{diag}(2,-1,-1)/\sqrt6$。从 $\boldsymbol P_-=\boldsymbol 0,\alpha_-=0$ 出发，给定

$$
\boldsymbol\varepsilon=0.0002\,\mathbf I+0.003\,b\,\boldsymbol A,
\quad K=80\,000\,\mathrm{MPa},\quad G=40\,000\,\mathrm{MPa},\quad
Y_0=120\,\mathrm{MPa}.
$$

体积应力为 $48\,\mathrm{MPa}$ 乘 $\mathbf I$。弹性预测给 $\boldsymbol s^{\rm tr}=240\,b\,\boldsymbol A\,\mathrm{MPa}$，所以 $q^{\rm tr}=240\,\mathrm{MPa}$。若取 $H=30\,000\,\mathrm{MPa}$，等效塑性增量为 $(240-120)/(120\,000+30\,000)=0.0008$，新屈服应力为 $144\,\mathrm{MPa}$，新偏应力为 $144\,b\,\boldsymbol A\,\mathrm{MPa}$。若改用理想模型，等效塑性增量为 $0.001$，新偏应力为 $120\,b\,\boldsymbol A\,\mathrm{MPa}$。两个结果的体积应力都保持 $48\,\mathrm{MPa}$ 乘 $\mathbf I$。

例如只给 $\boldsymbol\varepsilon=0.001\,\mathbf I$，并保持相同的零塑性初值，体积应力可达 $240\,\mathrm{MPa}$ 乘 $\mathbf I$，但试偏应力为零，模型仍给 $\Delta\alpha=0$。若用总应力的 Frobenius 范数直接比较屈服，会在这个例子中错误地触发塑性。实际的校正先从总应变提取偏量，再同时更新塑性应变和累积状态。

## 习题

<div data-mb-exercise="radial-return-pure-shear-yield">

**练习 3.1** 应力的三个对角项均为 $m$，第 $(1,2)$ 和 $(2,1)$ 项均为 $\tau$，其余项为零。求偏应力、Frobenius 范数和 von Mises 等效应力。若当前屈服应力为 $Y$，给出 $\tau$ 的可接受范围。

</div>

<div data-mb-exercise="radial-return-elastic-with-volume">

**练习 3.2** 仍记 $\boldsymbol A=\operatorname{diag}(2,-1,-1)/\sqrt6$，取 $G=30\,000\,\mathrm{MPa}$、$K=70\,000\,\mathrm{MPa}$、$Y_0=90\,\mathrm{MPa}$、$H=0$。旧状态为 $\boldsymbol P_-=0.0004\boldsymbol A$、$\alpha_-=0.0004b$，总应变为 $0.0001\mathbf I+0.0014\boldsymbol A$。求试偏应力、实际应力与新塑性应变。

</div>

<div data-mb-exercise="radial-return-hardening-direction">

**练习 3.3** 令 $\boldsymbol B$ 只在 $(1,2),(2,1)$ 两个矩阵项取 $1/\sqrt2$，其余为零。令 $G=50\,000\,\mathrm{MPa}$、$H=50\,000\,\mathrm{MPa}$、$Y_0=100\,\mathrm{MPa}$，旧状态为 $\boldsymbol P_-=0.0002\boldsymbol A$、$\alpha_-=0.001$。给定无迹的总应变 $\boldsymbol\varepsilon=\boldsymbol P_-+0.003b\boldsymbol B$。求等效塑性增量、新屈服应力及塑性应变增量的方向。

</div>

<div data-mb-exercise="radial-return-not-componentwise">

**练习 3.4** 取理想模型 $H=0$，假设 $\boldsymbol s^{\rm tr}=\rho_0(\boldsymbol A+\boldsymbol B)$，其中 $\boldsymbol A,\boldsymbol B$ 为上题中的两个正交单位方向。检验把这两个方向的系数各自限制在 $[-\rho_0,\rho_0]$ 后的结果是否容许，并求正确的径向返回应力。

</div>

<div data-mb-exercise="radial-return-volume-invariance">

**练习 3.5** 在旧状态、模量和硬化参数不变时，将同一个应变步的总应变从 $\boldsymbol\varepsilon$ 改为 $\boldsymbol\varepsilon+\eta\mathbf I$，其中 $\eta$ 是足够小的实数。比较两次更新的等效塑性增量、塑性应变与应力，并求它们的体积储能之差。

</div>
