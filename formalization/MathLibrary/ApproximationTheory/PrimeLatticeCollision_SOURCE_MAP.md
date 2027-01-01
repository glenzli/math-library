# Approximation Theory — Ch80.1 true prime-field generator collisions

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Source L7–17, anchor h-bde7bdd6eb517752.

真实素数秩一格点随机非零生成向量：有限域 ZMod p 实际全部非零向量均匀 PMF，提升为整数代表后实际节点数 p，原整数频率碰撞真实对偶条件与有限域核一致，实际全或非零线性泛函核计数给 π_p(k)=1 或 (p^{d−1}−1)/(p^d−1)，后者严格小于1/p且d=1为0。 在素数条件 Fact p.Prime、正维数上构造真实 ZMod p 向量非零 subtype 与真实均匀 PMF；整数提升为 val 的原频率类型，回到模 p 精确原值。gcd 整除素数只能1或p，若p则全部坐标模p为零与真实非零矛盾；应用原 Ch79 真实节点基数等于p。真实整数 dot 的对偶模同余等价 ZMod p 线性映射到零。全坐标被p整除时全空间撞入，实际事件全；否则选择非零坐标用 Pi.single 显式构造任意标量原像，证明实际线性泛函满射；Mathlib rank-nullity 及有限域实际向量空间 cardinal 给核 p^{d−1}，核含零，碰撞事件与核中非零 subtype 显式双射，扣零后p^{d−1}−1。真实 uniformOfFintype PMF.toOuterMeasure 事件概率严格由实际有限事件基数除p^d−1，转实数并证分母正，严格 q<1/p；d=1恰零。未声称完成后续随机联合 MSE 或选择存在性。
