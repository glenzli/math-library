# 第十三章　椭圆方程的模态为什么排成一个序列

沿一根两端固定的细杆，可以写出一列正弦模态：短波变化得快，需要更多梯度能量。把系数换成随位置变化的材料，或者把固定边值换成 Robin 条件，正弦公式一般不能直接用。但可以把问题倒过来：把右端项送到弱解，这个逆向映射会增加正则性，再把解看回平方可积空间时就变成紧算子。这一步说明特征值为何离散，也给出一个不必预知模态便能比较特征值的办法。

## 13.1 先构造逆向映射

继续在 $Q=(0,1)^d$ 取实的、有界可测、一致椭圆系数 $A$，本章额外要求 $A=A^{\mathsf T}$。三个齐次边界问题分别用以下空间：

- Dirichlet：$H=L^2(Q),\ V=H_0^1(Q)$。
- Robin：$H=L^2(Q),\ V=H^1(Q)$，$\beta\ge0$ 有界且 $\int_{\partial Q}\beta>0$。
- Neumann 约去常数后：$H=L^2_0(Q),\ V=H^1(Q)\cap L^2_0(Q)$，其中 $L^2_0(Q)$ 表示零均值。最后将零特征值单独补回全空间。

Dirichlet 与 Neumann 只用 $a(u,v)=\int_Q A\nabla u\cdot\nabla v$；Robin 能量在此基础上加 $\int_{\partial Q}\beta\gamma u\,\gamma v$。前文的强制性与对称性使 $a$ 是 $V$ 的内积，诱导范数 $\|\cdot\|_a$ 与 $H^1$ 范数等价，故 $V$ 对该范数完备。由光滑紧支撑函数在 $L^2$ 的稠密性，$V$ 在 $H$ 中稠密；零均值情形可对逼近函数逐个减去均值。

**命题 13.1（紧、正、自伴的解算子）。** 给定 $f\in H$，令 $Kf=u\in V$ 为 $a(u,v)=(f,v)_H$ 对所有 $v\in V$ 成立的唯一解。把 $K$ 看作 $H\to H$ 时，它紧、自伴、正，且核为零。

**证明。** 定理 11.1 给 $\|Kf\|_{H^1}\le C\|f\|_H$。第十章的紧性使有界输入的解列在 $L^2$ 有收敛子列，零均值子空间在 $L^2$ 闭，所以该情形也成立。记 $u=Kf,\ w=Kh$，由对称性有 $(f,Kh)_H=a(u,w)=a(w,u)=(Kf,h)_H$。取 $h=f$ 有 $(f,Kf)_H=a(u,u)\ge0$。若 $Kf=0$，则 $(f,v)_H=0$ 对所有 $v\in V$ 成立，由稠密性得 $f=0$。这不表示 $K^{-1}$ 在整个 $H$ 上都有定义且有界。

## 13.2 逆向特征值取倒数，得到弱方程的频谱

**定理 13.2（正特征值与两种展开）。** 存在 $H$ 的正交归一基 $(\phi_j)_{j\ge1}\subset V$ 及 $0<\lambda_1\le\lambda_2\le\cdots\to\infty$，按重数排好，使
$$
a(\phi_j,v)=\lambda_j(\phi_j,v)_H \quad(v\in V). \tag{13.1}
$$
对 $u\in V$，有 $a(u,u)=\sum_{j\ge1}\lambda_j|(u,\phi_j)_H|^2$。对 $f\in H$，弱解为
$$
Kf=\sum_{j\ge1}\frac{(f,\phi_j)_H}{\lambda_j}\phi_j, \tag{13.2}
$$
并且该级数不只在 $H$ 收敛，也在能量范数收敛。

**证明。** 《泛函分析》定理 13.4 给紧自伴算子按非零特征值的正交分解。命题 13.1 的正性和零核说明这些特征值都为正，且对应基已经覆盖 $H$。因为 $H$ 无限维，特征值列无限并趋零。把 $K$ 的第 $j$ 个特征值记为 $1/\lambda_j$，则 $\phi_j=\lambda_j K\phi_j\in V$，由弱式得（13.1）；反过来，（13.1）的非零特征函数也是 $K$ 的特征函数，特征值取倒数。由（13.1），$\phi_j/\sqrt{\lambda_j}$ 是 $a$-正交归一列；若 $u\in V$ 对这列在 $a$ 中全正交，则 $(u,\phi_j)_H=0$ 对每个 $j$ 成立，从而 $u=0$。所以它是 $V$ 的完备基，能量公式是该基的 Parseval 等式。对 $Kf$ 应用弱式测试 $\phi_j$，得各展开系数及能量收敛。

全 Neumann 问题的常数满足 $a(1,v)=0$，给出一维的零特征空间（立方体连通）。零均值模态的弱等式可由给测试函数减均值延伸到整个 $H^1$。常数模式没有正特征值可取倒数，因此非零均值的 Neumann 源项不能直接塞进（13.2）。

## 13.3 用子空间比较，不需要先算出模态

**定理 13.3（极小极大值）。** 记 $R(v)=a(v,v)/\|v\|_H^2$ 对 $v\in V\setminus\{0\}$，则
$$
\lambda_k=\min_{\substack{W\subset V\\\dim W=k}}
\ \max_{v\in W\setminus\{0\}}R(v). \tag{13.3}
$$
特别地，满足 $H$ 单位范数的状态里，第一模态的能量最小。只用固定有限维试探空间得到的第 $k$ 个值，给真实 $\lambda_k$ 的上界。

**证明。** 在 $\operatorname{span}\{\phi_1,\ldots,\phi_k\}$ 上，$R$ 是 $\lambda_1,\ldots,\lambda_k$ 按系数平方加权的平均，最大值为 $\lambda_k$。对另一个 $k$ 维子空间，同时令与前 $k-1$ 个 $\phi_j$ 的内积为零，至多施加 $k-1$ 个线性条件，仍有非零 $v$。由谱展开，该 $v$ 的非零系数都对应 $\lambda_j\ge\lambda_k$，故 $R(v)\ge\lambda_k$。所取上下界一致。若只允许 $W$ 包含在固定试探空间（维度至少 $k$）中，候选变少，最小值不会更小。

**例 13.4（边界交换变强，最小能量不会降低）。** 同一 $A$ 下，若两个 Robin 权重满足 $\beta_2\ge\beta_1$ 且都有正积分，则每个非零 $v$ 的 Rayleigh 商在 $\beta_2$ 时不小于在 $\beta_1$ 时。因此 $\lambda_k(\beta_2)\ge\lambda_k(\beta_1)$。这不要求两问题的特征函数相同。另一方面，试探常数 $v=1$ 给 $\lambda_1(\beta)\le\int_{\partial Q}\beta/|Q|$；权重一致趋零时，第一正特征值可以缩到零。

### 延伸阅读

紧自伴谱分解也可与 [Stanford 的泛函分析讲义，第 4.7 节](https://math.stanford.edu/~feferman/papers/pfa%281%29.pdf#page=139) 对照。本章尚未估计特征值的精细增长率，也没有断言点源对应的 Green 函数可由（13.2）逐点相加。

## 习题

<div data-mb-exercise="ch13-ex01">

**13.1** 在单位正方形上取 $A=I$ 且用 Dirichlet 条件。证明 $\sin(2\pi x_1)\sin(\pi x_2)$ 和 $\sin(\pi x_1)\sin(2\pi x_2)$ 是两个 $L^2$ 正交的弱特征函数。它们说明哪个特征值的重数至少为二？

</div>

<div data-mb-exercise="ch13-ex02">

**13.2** 在单位立方体上证明 Dirichlet Laplace 的第一特征值恰为 $d\pi^2$。提示：对 $w\in C_c^\infty(0,1)$ 写 $w=\sin(\pi x)\,z(x)$，展开并对交叉项分部积分，再沿各坐标使用所得估计。

</div>

<div data-mb-exercise="ch13-ex03">

**13.3** 设 $u=Kf,\ u_M=\sum_{j\le M}(f,\phi_j)_H\phi_j/\lambda_j$。证明 $\|u-u_M\|_H\le\|f\|_H/\lambda_{M+1}$、$\|u-u_M\|_a\le\|f\|_H/\sqrt{\lambda_{M+1}}$，并找一个同时达到两个界的单位 $f$。

</div>

<div data-mb-exercise="ch13-ex04">

**13.4** 设同一个 $A$ 下有齐次 Robin 与 Dirichlet 问题，Robin 权重非负且正积分。证明每个 $k$ 都有 $\lambda_k^{\rm Robin}\le\lambda_k^{\rm Dirichlet}$，即使对一个非零迹测试函数而言把 $\beta$ 增大本来会提高能量。

</div>

<div data-mb-exercise="ch13-ex05">

**13.5** 取 $A=I$ 的齐次 Neumann 问题。识别零特征空间和其余模态的均值，验证 $\cos(\pi x_1)$ 是一个正特征函数。只根据本题验证，能给出第一正特征值的哪个方向的界？

</div>
