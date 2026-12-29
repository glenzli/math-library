# 连续相干核、紧协方差及谱模态

真实联合可测复标量场位于概率空间与 Borel 测量区域的积空间，平均平方能量有限。正文的内积线性在第一变量；Lean 使用第二变量线性，解释时交换内积参数，原相干核的次序保持不变。

命题 #h-9f4262214b50c26c（正、自伴、紧）：$W(x,y)=\mathbb E[E(x)\overline{E(y)}]$，$I(x)=\mathbb E|E(x)|^2$。$K$ 是在 $L^2(D)$ 上由 $W$ 定义的真实积分算子，具有 $K u(x)=\int W(x,y)u(y)\,dy$ 的几乎处处表示，且有界、正、自伴、紧。测试等式 $\langle Ku,v\rangle=\mathbb E[\langle u,E\rangle\langle E,v\rangle]$；$|W(x,y)|^2\le I(x)I(y)$ 几乎处处，$W\in L^2(D^2)$。任意正交归一完备基上的 $\sum_j\|Ke_j\|^2$ 可和，其值为 $\|W\|_{L^2(D^2)}^2$，因此 Hilbert–Schmidt 范数恰等于核的 $L^2$ 范数。

定理 #h-3526630668b5f0d0（连续相干模态与迹）：对非零相干算子，存在正特征值及对应正交归一模态，共有有限或可数多个。正特征模的真实核级数 $W=\sum_j\lambda_j\psi_j\otimes\overline{\psi_j}$ 在积空间 $L^2$ 中收敛，$\sum_j\lambda_j=\mathbb E\|E\|^2=\int I$。真实模系数 $a_j=\langle E,\psi_j\rangle$ 的原始二阶平均为 $\mathbb E(a_i\overline{a_j})=\lambda_i\mathbf1_{i=j}$；零特征模的系数几乎处处为零。级数不声称逐点对角线收敛，二阶不相关也不声称统计独立。

命题 #h-44f9dcc34e081cd1（传播与相干算子）：对真实输入场及有界复线性算子 $U:H\to H_{\mathrm{out}}$，输出相干算子为 $UKU^*$，输出总强度为 $\mathbb E\|UE\|^2$。若 $U$ 保范数，非零正特征值及各特征空间的维数不变；若 $U$ 为收缩，输出总强度不增。

习题 #h-ad2fb441ccdf13f6（相位屏）：将测量区域上的场乘以实可测相位函数 $e^{i\phi(x)}$。求输出相干核，证明光强分布与正特征值不变。

解答 #h-1fe8ea745bf912d7（对应 @h-ad2fb441ccdf13f6）：$W_{\mathrm{out}}(x,y)=e^{i(\phi(x)-\phi(y))}W(x,y)$，$I_{\mathrm{out}}=I$。相位乘子是 $L^2$ 上的满射保范数复线性映射，逆乘共轭相位，真实输出算子由 $UKU^*$ 给出，正特征值和相应重数保持。这里不声称模态形状或非对角核相位本身不变。
