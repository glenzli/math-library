# Exercise 32.1 — unique transverse stable/unstable tangent-data splitting

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter 32 lines 58–62, paired answer 1799–1803, context 20–23 and 27–42. Actual metric covector kernel, real graph submodules, exact positions, existence and uniqueness, actual true tangent-space specialization.

完整原题和配答。任意实向量空间、实际线性双线性型 g 和固定初速度 v；与真实切空间正交的横截子空间定义为真实线性协向量 g(v,·) 的核，而非加入新公理的横截对象。乘积数据的真实稳定和不稳定部分分别是第二分量等于−κ及+κ倍第一分量的真实子模，零、加法和数乘闭合。显式取 u₋=1/2·(u−κ⁻¹w)、u₊=1/2·(u+κ⁻¹w)，严格证明位置和 u、差 κ⁻¹w；真数据两部分的线性和恰为输入 d。对任意其他满足两图和相同总和的候选，以 Product.fst/snd 从等式取出真实两个分量，反推位置差和，严格证明每一部分等于显式候选；因此存在且唯一。全部位置及速度的实际值仍处于度量协向量核，真实垂直性逐个验证，显式公式在原切空间上也完全等同。一般向量空间代数证明直接适用于任意黎曼切空间，并独立特化到本书已建立真实曲线商 Tangent 上的实际正定 Metric，非仅替换为空间的数值模型。原题仅问固定横截数据的代数分解，不假定一般测地流/ODE/标架存在，也不冒充证明32.1全局定理。

Exact source SHA256: 8c404ed65f7932159c6366cac497c7ef1dff26a7d7f2df48c42537c4487988fa

Exact paired answer SHA256: f3e6317d4913c993cc278084a9732f11b7799a86f612df9a42f8f72f53b98164
