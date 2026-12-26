# 第一百零一章　改变基础代数时 Fredholm 指数怎样随之搬运

在 K 群配对中，一个代数提供待检测的投影或酉元，另一个代数提供 Hilbert 模的内积值与指标类。对于这两个代数，合理的变化应当产生两个不同方向的作用：预先改变被表示的代数，以及通过内张量积改变模的基础代数。本章从具体的跨模紧算子公式证明后者保留 Fredholm 性，并利用有限增广证明指标类随基础代数同态自然变换。它还给出这些相位数据与有界 Kasparov 循环的关系，明确接下来一般双变量理论需要另外处理哪些问题。

## 101.1　通过含幺同态扩张模的基础代数

设 $B,D$ 为非零含幺 $C^*$ 代数，$\psi:B\to D$ 为含幺星同态，不要求忠实。将 $D$ 视为标准 Hilbert 右 $D$ 模，其左 $B$ 作用为 $b\cdot d=\psi(b)d$。若 $E$ 是 Hilbert $B$ 模，定义
$$
E_\psi=E\otimes_B D.
$$
这是[第七十九章](79_interior_tensor_products_and_composition_of_cp_correspondences.md)的内张量积。对纯张量有
$$
\langle x\otimes d,y\otimes d'\rangle_D
=d^*\psi(\langle x,y\rangle_B)d' .
$$

**命题 101.1（模与算子的扩张）。** 这一构造具有以下性质：

1. 若 $E$ 可数生成，则 $E_\psi$ 可数生成；若 $E$ 是标准有限列模 $B^m$，则 $(B^m)_\psi\cong D^m$，而 $(H_B)_\psi\cong H_D$。
2. 每个 $T\in\mathcal L(E,F)$ 诱导可伴随算子 $T_\psi=T\otimes1\in\mathcal L(E_\psi,F_\psi)$，它保持合成、伴随及单位，且 $\|T_\psi\|\le\|T\|$。
3. 若 $T\in\mathcal K(E,F)$，则 $T_\psi\in\mathcal K(E_\psi,F_\psi)$。

**证明。** 对 1，若 $(x_j)$ 可数生成 $E$，任何 $x\otimes d$ 可由 $\sum_j(x_j b_j)\otimes d=\sum_j(x_j\otimes1)\psi(b_j)d$ 的有限和逼近（利用纯张量范数界）。纯张量和稠密，所以 $(x_j\otimes1)$ 可数生成扩张后的模。对 $B^m$，映射
$$
(b_i)\otimes d\longmapsto(\psi(b_i)d)_i
$$
保持内积、尊重平衡且满射（每个标准列上的任意值可由 $e_i\otimes d$ 得到），故为酉同构。对标准无限列模，先在有限支撑列上定义同一映射，再由有限和内积匹配延拓。有限列张量和稠密（先逼近内侧列，再用纯张量范数界），其像覆盖所有有限支撑 $D$ 列，故延拓为 $(H_B)_\psi\cong H_D$。

对 2，可将 $T$ 放进 $E\oplus F$ 的相应非对角块，在该直接和的扩张模上应用命题 79.2，得到相应非对角块算子 $T_\psi$。这里
$$
(E\oplus F)_\psi\cong E_\psi\oplus F_\psi
$$
由 $(x,y)\otimes d\mapsto(x\otimes d,y\otimes d)$ 的线性延拓给出，内积逐项相加且像包含两侧的纯张量，所以酉同构。这证明跨模情况的伴随、范数界与良定义性；合成关系也在纯张量上成立后延拓。

对 3，关键是含幺基础扩张下的秩一等式
$$
(\theta_{x,y})_\psi=\theta_{x\otimes1_D,\,y\otimes1_D}.
$$
确实，两边对 $z\otimes d$ 的作用分别为
$$
(x\langle y,z\rangle)\otimes d
=(x\otimes1_D)\psi(\langle y,z\rangle)d
=x\otimes1_D\,\langle y\otimes1_D,z\otimes d\rangle_D .
$$
由稠密性等式成立。有限和经扩张仍有限秩一，而算子扩张收缩，因此闭线性张成也被送入模紧算子。

若 $E$ 与 $F$ 经过扩张后某份变为零模，所有这些式子仍按零模算子解释。我们没有假设 $\psi$ 忠实，故也不宣称 $T_\psi$ 一定保持范数。

## 101.2　有限投射模类与指数的自然性

含幺星同态 $\psi:B\to D$ 逐矩阵发送投影和部分等距见证，因此给出群同态
$$
\psi_*:K_0(B)\to K_0(D),\qquad [p]-[q]\mapsto[\psi^{(n)}(p)]-[\psi^{(m)}(q)]
$$
（两投影允许有不同矩阵大小）。

**命题 101.2（投射模经扩张保持其矩阵类）。** 若有限生成投射 Hilbert $B$ 模 $E\cong p B^n$，则 $E_\psi\cong\psi^{(n)}(p)D^n$，从而 $[E_\psi]=\psi_*[E]$。

**证明。** 将 $B^n=pB^n\oplus(1-p)B^n$ 作基础扩张，按命题 101.1 的直接和识别得到 $D^n$。原投影 $p$ 是标准列模的矩阵作用，它扩张后，在 $D^n$ 识别中逐元素为 $\psi^{(n)}(p)$（在标准列张量上直接计算）。对应的第一分量便是该投影像，证明所需同构。一般 $E$ 先使用给定的酉模同构，并注意其扩张仍为酉同构。若 $p$ 被 $\psi$ 完全杀掉，则投影像成为零模，类也相应为零。

**定理 101.3（跨模 Fredholm 指数的基础扩张自然性）。** 若 $T\in\mathcal L(E,F)$ 为 Hilbert $B$ 模之间的 Fredholm 算子，则 $T_\psi$ 为 Hilbert $D$ 模之间的 Fredholm 算子，而且
$$
\operatorname{ind}_D(T_\psi)=\psi_*\operatorname{ind}_B(T).
$$

**证明。** 把 $T$ 的参数逆 $S$ 同时扩张。由命题 101.1，两个模紧误差仍模紧，故 $S_\psi$ 为 $T_\psi$ 的参数逆。

选择第九十八章的有限增广满射 $R=(T,B_0):E\oplus B^m\to F$，其核投影记为 $e$。若 $F\ne0$，令 $Q=R^*(RR^*)^{-1}$，为可伴随右逆；$F=0$ 也可取零右逆。扩张后 $R_\psi=(T_\psi,(B_0)_\psi)$ 在 $E_\psi\oplus D^m$ 上仍满射，因为 $R_\psi Q_\psi=1_{F_\psi}$。由上章的正交核投影公式，$e=1-QR$，而扩张保持合成与伴随，故其核投影为
$$
e_\psi=1-Q_\psi R_\psi.
$$
若 $F_\psi=0$，这就是全源模的恒等投影；公式仍成立。若非零，也可由扩张保留正平方逆，见它确是增广行的正交核投影。进一步，$e_\psi$ 的像与 $(\ker R)_\psi$ 自然酉同构：原模分成 $e$ 与 $1-e$ 的两个正交分量，扩张保持直接和，第一分量上的恒等算子就是 $e_\psi$。

因此
$$
\begin{aligned}
\operatorname{ind}_D(T_\psi)
&=[(\ker R)_\psi]-[D^m]\\
&=\psi_*[\ker R]-\psi_*[B^m]
=\psi_*\operatorname{ind}_B(T),
\end{aligned}
$$
其中使用命题 101.2，以及 $\psi$ 含幺确保自由模的单位类正确搬运。这一证明直接采用有限增广的核，无需假设内张量积对任意非闭代数正合列都有保持性。

## 101.3　配对的两变量作用

设 $\mathcal C$ 为被表示的含幺代数。对第九十九章的奇投影数据 $(E,\rho,P)$，基础扩张得到 $(E_\psi,\rho_\psi,P_\psi)$，其中 $\rho_\psi(c)=(\rho(c))_\psi$、$P_\psi=P\otimes1$。由于星结构与模紧性保持，它仍是奇数据。偶数据 $(E_0,E_1,\rho_0,\rho_1,V)$ 同时扩张其两个模及跨模算子，仍满足第九十九章的全部模紧条件。

**命题 101.4（两变量的指数配对自然性）。** 对上述奇偶数据，记固定数据给出的配对为 $\langle\cdot,\mathscr D\rangle$。若 $\psi:B\to D$ 是含幺星同态，则
$$
\langle x,\mathscr D_\psi\rangle=\psi_*\langle x,\mathscr D\rangle.
$$
另一方面，若 $\alpha:\mathcal C'\to\mathcal C$ 是含幺星同态，用 $\rho\circ\alpha$（偶情形用两表示分别复合）定义拉回数据 $\alpha^*\mathscr D$，则
$$
\langle y,\alpha^*\mathscr D\rangle=\langle\alpha_*y,\mathscr D\rangle.
$$
两式分别适用于第一 K 群奇配对和第零 K 群偶配对。

**证明。** 对奇情形给酉元 $u$，原压缩模 $P_nE^n$ 扩张为 $(P_\psi)_n E_\psi^n$（由直接和分解同命题 101.2 的论证），原压缩算子的扩张正好是新表示及新投影所得压缩。因此由定理 101.3 指数映射等式成立。偶情形同理：源、目标的两个压缩模分别扩张，跨模压缩算子仍是扩张后的算子，应用同一定理。它们在矩阵代表层面相容，从而在稳定类和形式差层面也相容。

对拉回数据，用 $\mathcal C'$ 中的酉元或投影代表作压缩时，复合表示所得到的算子，恰就是先将该矩阵代表经 $\alpha$ 送到 $\mathcal C$ 再用原表示所得的算子；两侧指数因此完全一致。稳定路径、投影等价和形式差均由星同态保存，故给出所述等式。

第一个等式反映模基础代数的协变性，而第二个等式反映被表示代数在循环数据中的逆变性。它们也适用于第一百章标准模上的一般奇相位：标准模扩张仍为标准模，乘子和紧理想均由扩张星同态保存，因此诱导余代数间的含幺同态；商中 $w_u$ 恰送到新相位得到的酉元。取其任意 Fredholm 提升并应用定理 101.3 即得自然性。

## 101.4　与有界 Kasparov 循环的联系

在含幺表示的范围内，一份常用的有界 Kasparov 循环数据包括可数生成 Hilbert $B$ 模 $E$、被研究代数 $\mathcal C$ 的星表示 $\rho$，以及算子 $F\in\mathcal L(E)$，满足
$$
[F,\rho(c)],\quad (F^2-1)\rho(c),\quad(F-F^*)\rho(c)\in\mathcal K(E)
\qquad(c\in\mathcal C).
$$
若 $\rho$ 含幺，后两个条件取 $c=1$ 就成为 $F^2-1$ 与 $F-F^*$ 模紧。这与第一百章的奇相位条件完全匹配（那里将模限制为标准无限列模以便直接使用余代数指数）。

偶型数据还配备 $\mathbb Z/2$-分次 $E=E_0\oplus E_1$，令表示保持分次、$F$ 交换分次。由于 $F-F^*$ 模紧，可将 $F$ 换成其自伴部分且保持这些模紧条件；在分次分块下成为
$$
F=\begin{pmatrix}0&V^*\\V&0\end{pmatrix},\qquad
\rho(c)=\begin{pmatrix}\rho_0(c)&0\\0&\rho_1(c)\end{pmatrix}.
$$
则 $F^2-1$ 模紧正是 $V^*V-1$ 和 $VV^*-1$ 模紧，交换子条件正是第九十九章的跨模交织条件（另一个块由伴随得到）。

因此前面讨论的指标配对、基础扩张和拉回，是从这种双变量循环数据可以实际验证的一部分运算。但完整的 $KK$ 理论还需要定义一般表示情形的等价关系、同伦（通常通过区间函数代数中的模）、退化循环、稳定与乘积存在性等。这里已证明的只是有限增广指标及具体循环运算的自然性，未以这些结果替代一般 Kasparov 乘积定理。

## 习题

[查看本章题解](SOLUTIONS.md#第一百零一章)

<div data-mb-exercise="ch101-ex01">

**练习 101.1（扩张可能杀死模）。** 令 $B=\mathbb C\oplus\mathbb C$、$D=\mathbb C$，$\psi(a,b)=a$。把有限投射模 $E=pB$ 进行基础扩张，其中 $p=(0,1)$。计算 $E_\psi$，说明为什么不能无条件宣称扩张映射等距。

</div>

<div data-mb-exercise="ch101-ex02">

**练习 101.2（秩一算子的扩张）。** 任取 $x,y\in E$。在纯张量 $z\otimes d$ 上核对 $(\theta_{x,y})_\psi=\theta_{x\otimes1,y\otimes1}$，并用这个式子说明任意模紧算子扩张后仍模紧。

</div>

<div data-mb-exercise="ch101-ex03">

**练习 101.3（投影移位的基础扩张）。** 对第八十九章对应 $p\in M_n(B)$ 的移位算子 $T_p$，在 $(H_B^n)_\psi\cong H_D^n$ 下识别 $(T_p)_\psi$，计算其指数。

</div>

<div data-mb-exercise="ch101-ex04">

**练习 101.4（拉回圆周坐标的奇配对）。** 将第九十九章 Hardy 奇数据通过 $\alpha:C(\mathbb T)\to C(\mathbb T)$、$\alpha(f)(z)=f(z^r)$（$r\ge1$）拉回。计算拉回之后坐标酉元 $u(z)=z$ 的指标配对。

</div>

<div data-mb-exercise="ch101-ex05">

**练习 101.5（偶循环的分块条件）。** 对分次模 $E_0\oplus E_1$，给出含幺块对角表示和自伴奇算子 $F=\begin{pmatrix}0&V^*\\V&0\end{pmatrix}$。逐块展开 $F^2-1$ 与 $[F,\rho(c)]$，并从它们的模紧性推出第九十九章的偶数据条件。

</div>
